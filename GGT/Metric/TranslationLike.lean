/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Translation-like actions and the wobbling group

**Source.** F. M. Schneider, [Corollary 2.3](https://arxiv.org/pdf/1702.07955#page=6).
Use left actions by permutations. The displacement bound depends on the
acting element and is uniform over all points.
-/

@[expose] public section

namespace Metric

variable {G X : Type*} [Group G] [PseudoMetricSpace X]

/-- Permutations at bounded distance from the identity. -/
def wobblingGroup (X : Type*) [PseudoMetricSpace X] : Subgroup (Equiv.Perm X) where
  carrier := {u | ∃ r : ℕ, ∀ x, dist x (u x) ≤ r}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro u v ⟨r, hr⟩ ⟨s, hs⟩
    refine ⟨s + r, fun x ↦ ?_⟩
    rw [Nat.cast_add]
    exact (dist_triangle _ (v x) _).trans (add_le_add (hs x) (hr _))
  inv_mem' := by
    rintro u ⟨r, hr⟩
    refine ⟨r, fun x ↦ ?_⟩
    rw [dist_comm]
    simpa using hr (u.symm x)

/-- Freeness means that each orbit map is injective. -/
def TranslationLike (ρ : G →* Equiv.Perm X) : Prop :=
  (∀ x, Function.Injective (fun g ↦ ρ g x)) ∧ ∀ g, ρ g ∈ wobblingGroup X

/-- A nonempty space lets us view the acting group as a subgroup of the wobbling group. -/
theorem TranslationLike.exists_embedding [Nonempty X] {ρ : G →* Equiv.Perm X}
    (h : TranslationLike ρ) :
    ∃ φ : G →* wobblingGroup X, Function.Injective φ ∧
      ∀ x, Function.Injective (fun g ↦ (φ g).val x) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨ρ.codRestrict _ h.2, ?_, h.1⟩
  exact fun _ _ he ↦ h.1 x (congrArg (fun u : wobblingGroup X ↦ u.val x) he)

/-- Only the generators need to have bounded displacement. -/
theorem mem_wobblingGroup_of_generators {α : Type*} (ρ : FreeGroup α →* Equiv.Perm X)
    (h : ∀ a, ρ (FreeGroup.of a) ∈ wobblingGroup X) (g : FreeGroup α) :
    ρ g ∈ wobblingGroup X := by
  have he : Subgroup.closure (Set.range (FreeGroup.of (α := α))) ≤
      (wobblingGroup X).comap ρ := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a, rfl⟩
    exact h a
  rw [FreeGroup.closure_range_of] at he
  exact he (Subgroup.mem_top g)

end Metric
