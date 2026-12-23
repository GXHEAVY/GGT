/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.TranslationLike
public import GGT.Metric.RegularForest
public import GGT.FreeGroup.ForestAction
public import GGT.FreeGroup.Nonamenable
public import GGT.Amenability.QuasiIsometry

/-!
# The geometric von Neumann theorem

**Source.** F. M. Schneider, [Corollary 2.3](https://arxiv.org/pdf/1702.07955#page=6).
We prove the metric statement for free groups of arbitrary nonabelian
finite rank. In the reverse direction any nonamenable acting group suffices.
-/

public section

open MulAction

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- A free action by bounded permutations of a nonamenable group precludes
amenability of the space. No assumption on metric balls is needed here. -/
theorem TranslationLike.doubling {G : Type*} [Group G] {ρ : G →* Equiv.Perm X}
    (h : TranslationLike ρ) (hg : ¬ HasInvariantProbability G G) : HasDoublingCondition X := by
  let : MulAction G X := MulAction.compHom X ρ
  have hn : ¬ HasInvariantProbability G X := fun ha ↦ hg (ha.of_free h.1)
  obtain ⟨e, K, hk, he⟩ := isParadoxical_iff_not_amenable.mpr hn
  have hb (g : G) : ∃ r : ℕ, ∀ x : X, dist x (g • x) ≤ r := h.2 g
  choose r hr using hb
  obtain ⟨R, hR⟩ := (hk.image r).bddAbove
  apply hasDoublingCondition_of_injective_copies (r := R) e.injective
  intro p
  obtain ⟨g, hkg, heq⟩ := he p
  rw [heq]
  exact (hr g p.2).trans (Nat.cast_le.mpr (hR (Set.mem_image_of_mem _ hkg)))

/-- Use two matching labels for each generator. -/
theorem HasDoublingCondition.exists_translationLike (h : HasDoublingCondition X)
    (hx : UniformlyLocallyFinite X) (α : Type*) [Finite α] :
    ∃ ρ : FreeGroup α →* Equiv.Perm X, TranslationLike ρ := by
  let := Fintype.ofFinite α
  let e := Fintype.equivFin (α × Bool)
  obtain ⟨r, D, m, ht, hr, hm, hi, ha⟩ := h.exists_forest_matchings hx (Fintype.card (α × Bool))
  obtain ⟨ρ, hρ, hadj⟩ := FreeGroup.exists_free_action_of_matchings ht (fun i ↦ m (e i))
    (fun i ↦ hm _) (fun x ↦ (hi x).comp e.injective)
    (fun i x ↦ (ha _ _).mpr ⟨e i, rfl⟩)
  exact ⟨ρ, hρ, mem_wobblingGroup_of_generators ρ fun a ↦
    ⟨r, fun x ↦ hr _ _ (hadj x (a, true))⟩⟩

/-- Rank one gives a translation-like integer action, possibly with several orbits. -/
theorem HasDoublingCondition.exists_int_translationLike (h : HasDoublingCondition X)
    (hx : UniformlyLocallyFinite X) :
    ∃ ρ : Multiplicative ℤ →* Equiv.Perm X, TranslationLike ρ := by
  obtain ⟨ρ, hi, hb⟩ := h.exists_translationLike hx Unit
  let e : Multiplicative ℤ ≃* FreeGroup Unit := FreeGroup.mulEquivIntOfUnique.symm
  exact ⟨ρ.comp e.toMonoidHom, fun x ↦ (hi x).comp e.injective, fun g ↦ hb (e g)⟩

theorem hasDoublingCondition_iff_translationLike (hx : UniformlyLocallyFinite X)
    (α : Type*) [Finite α] [Nontrivial α] :
    HasDoublingCondition X ↔ ∃ ρ : FreeGroup α →* Equiv.Perm X, TranslationLike ρ :=
  ⟨fun h ↦ h.exists_translationLike hx α,
    fun ⟨_, h⟩ ↦ h.doubling (FreeGroup.not_hasInvariantProbability α)⟩

/-- Schneider's semi-regular subgroup formulation needs a nonempty space
to conclude that the permutation representation is faithful. -/
theorem hasDoublingCondition_iff_wobblingGroup [Nonempty X] (hx : UniformlyLocallyFinite X) :
    HasDoublingCondition X ↔ ∃ φ : FreeGroup (Fin 2) →* wobblingGroup X,
      Function.Injective φ ∧ ∀ x, Function.Injective (fun g ↦ (φ g).val x) := by
  rw [hasDoublingCondition_iff_translationLike hx (Fin 2)]
  constructor
  · rintro ⟨ρ, h⟩
    exact h.exists_embedding
  · rintro ⟨φ, _, hφ⟩
    exact ⟨(wobblingGroup X).subtype.comp φ, hφ, fun g ↦ (φ g).property⟩

end Metric

namespace Group.Generators

open Metric

variable {G ι : Type*} [Group G] [Finite ι] (P : Generators G ι)

/-- The permutations act on the underlying set of the group, with bounded word displacement. -/
theorem not_amenable_iff_translationLike (α : Type*) [Finite α] [Nontrivial α] :
    ¬ HasInvariantProbability G G ↔ ∃ ρ : FreeGroup α →* Equiv.Perm G,
      (∀ x, Function.Injective (fun g ↦ ρ g x)) ∧
        ∀ g, ∃ r : ℕ, ∀ x, P.wordLength (x⁻¹ * ρ g x) ≤ r := by
  let := P.normedGroup
  have he := P.not_amenable_iff_metric_doubling.trans
    (hasDoublingCondition_iff_translationLike P.uniformlyLocallyFinite α)
  have hw (u : Equiv.Perm G) : u ∈ wobblingGroup G ↔
      ∃ r : ℕ, ∀ x, P.wordLength (x⁻¹ * u x) ≤ r := by
    change (∃ r : ℕ, ∀ x, (P.wordLength (x⁻¹ * u x) : ℝ) ≤ r) ↔ _
    simp only [Nat.cast_le]
  simpa only [TranslationLike, hw] using he

end Group.Generators
