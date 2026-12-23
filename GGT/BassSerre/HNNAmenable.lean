/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.HNN
public import GGT.Amenability.Tree
public import GGT.BassSerre.HNNIncidence

/-!
# When is an HNN extension amenable?

**Sources.** *Groups acting on trees*,
[Theorem 4.10](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf)
gives the two kinds of neighbours. Löh,
[Prop. 4.1.5](https://loeh.app.uni-regensburg.de/teaching/erg_ss2020/lecture_notes.pdf#page=151),
gives amenability inheritance. We use disjoint branches for the obstruction
and one-sided averaging for the ascending cases.
-/

public section

namespace BassSerre.HNN

open HNNExtension MulAction

variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)

local notation "E" => HNNExtension G A B φ

/-- Any chosen incoming and outgoing edge at the base can be traversed
consecutively by a single element and its iterates. -/
private theorem traverse (a b : G) :
    ∃ g : E, g • vertex φ 1 = (out φ 1 b).val ∧ g • (back φ 1 a).val = vertex φ 1 := by
  refine ⟨of b * t * (of a)⁻¹, ?_, ?_⟩
  · change vertex φ (_ * 1) = vertex φ (1 * of b * t)
    rw [mul_one, one_mul, ← map_inv, vertex_mul_of]
  · change vertex φ (of b * t * (of a)⁻¹ * (1 * of a * t⁻¹)) = vertex φ 1
    rw [one_mul, ← mul_assoc, inv_mul_cancel_right, mul_inv_cancel_right]
    simpa only [one_mul] using vertex_mul_of φ 1 b

/-- If both inclusions are proper, there is no invariant probability even
on the vertex set. No local finiteness hypothesis is required. -/
theorem not_amenable_action (ha : A ≠ ⊤) (hb : B ≠ ⊤) :
    ¬ HasInvariantProbability E (Vertex φ) := by
  obtain ⟨a, _, hA⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr ha)
  obtain ⟨b, _, hB⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hb)
  obtain ⟨g, gy, gz⟩ := traverse φ 1 1
  obtain ⟨k, ku, kv⟩ := traverse φ a b
  refine (isTree φ).no_probability_of_four_branches (invariant φ)
    _ _ _ _ _ g k gy gz ku kv (out φ 1 1).property (back φ 1 1).property
    (out φ 1 b).property (back φ 1 a).property ?_ ?_ ?_ ?_ ?_ ?_
  · exact Subtype.coe_ne_coe.mpr (out_ne_back φ 1 1 1)
  · exact Subtype.coe_ne_coe.mpr (out_ne_back φ 1 b a)
  · rw [Subtype.coe_ne_coe, ne_eq, out_eq, inv_one, one_mul]
    exact hB
  · exact Subtype.coe_ne_coe.mpr (out_ne_back φ 1 1 a)
  · exact (Subtype.coe_ne_coe.mpr (out_ne_back φ 1 b 1)).symm
  · rw [Subtype.coe_ne_coe, ne_eq, back_eq, inv_one, one_mul]
    exact hA

theorem amenable_iff :
    HasInvariantProbability E E ↔ HasInvariantProbability G G ∧ (A = ⊤ ∨ B = ⊤) := by
  constructor
  · intro h
    refine ⟨h.of_injective of (of_injective φ), ?_⟩
    by_contra! hn
    exact not_amenable_action φ hn.1 hn.2 (h.of_group (vertex φ 1))
  · rintro ⟨h, ht⟩
    exact (amenable_iff_of_ascending φ ht).mpr h

end BassSerre.HNN
