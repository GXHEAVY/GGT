/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.InvariantProbability
public import Mathlib.GroupTheory.FreeGroup.Orbit

/-!
# Non-amenability of free groups

**Source.** Tim Riley, *What is amenability?*,
[page 4](https://pi.math.cornell.edu/~riley/Talks/What_is_amenability.pdf#page=4).
For each generator the words starting with it or its inverse would have full mass.
Two distinct generators give disjoint sets of this kind.
-/

public section

open Set MulAction
open scoped ENNReal Pointwise

namespace FreeGroup

variable {α : Type*}

/-- With at least two basis elements there is no invariant finitely additive probability. -/
theorem not_hasInvariantProbability (α : Type*) [Nontrivial α] :
    ¬ HasInvariantProbability (FreeGroup α) (FreeGroup α) := by
  classical
  rintro ⟨m, h1, hadd, hinv⟩
  have mono : Monotone m := by
    intro s t h
    have he := hadd s (t \ s) disjoint_sdiff_right
    rw [union_sdiff_cancel h] at he
    exact he.symm ▸ le_self_add
  let W (a : α) := startsWith (a, true) ∪ startsWith (a, false)
  have full (a : α) : 1 ≤ m (W a) := by
    let S := startsWith (a, false)
    have hs : of a • Sᶜ ⊆ startsWith (a, true) := by
      rintro _ ⟨g, hg, rfl⟩
      exact startsWith_mk_mul g hg
    calc
      1 = m (Sᶜ ∪ S) := by rw [compl_union_self, h1]
      _ = m (of a • Sᶜ) + m S := by rw [hinv, hadd _ _ disjoint_compl_left]
      _ ≤ m (startsWith (a, true)) + m S := add_le_add_left (mono hs) _
      _ = m (W a) := (hadd _ _ (startsWith.disjoint_iff_ne.mpr (by simp))).symm
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hd : Disjoint (W a) (W b) := by
    simp [W, hab]
  apply ENNReal.one_lt_two.not_ge
  calc
    (2 : ℝ≥0∞) = 1 + 1 := one_add_one_eq_two.symm
    _ ≤ m (W a) + m (W b) := add_le_add (full a) (full b)
    _ = m (W a ∪ W b) := (hadd _ _ hd).symm
    _ ≤ m univ := mono (subset_univ _)
    _ = 1 := h1

/-- A group containing a nonabelian free subgroup cannot be amenable. -/
theorem not_injective_of_amenable [Nontrivial α] {G : Type*} [Group G]
    (h : HasInvariantProbability G G) (f : FreeGroup α →* G) : ¬ Function.Injective f :=
  fun hf ↦ not_hasInvariantProbability α (h.of_injective f hf)

end FreeGroup
