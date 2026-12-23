/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.Tree
public import GGT.Amenability.IndexTwo
public import GGT.BassSerre.CosetGraph

/-!
# Amenability and an edge of a tree

**Source.** The proof of
[Lemma 4.2](https://webdoc.sub.gwdg.de/ebook/serien/e/mpi_mathematik/2011/2010_093.pdf#page=13)
recalls the free subgroup obstruction for a nondegenerate amalgam. Here
we prove the obstruction by comparing the masses of opposite branches.
We allow infinite indices and treat the line case by two averaging steps.
-/

public section

open MulAction Set Subgroup
open scoped Pointwise

namespace SimpleGraph

/-- If neither endpoint stabiliser contains the other, an invariant
probability forces the edge stabiliser to have index two at each end.
The statement here gives one end. Apply it to the reversed edge for the other. -/
theorem IsTree.stabilizer_relIndex_of_probability {G V : Type*} [Group G] [MulAction G V]
    {D : SimpleGraph V} (t : D.IsTree) (hi : D.InvariantUnder G)
    (hp : HasInvariantProbability G V) {x y : V} (he : D.Adj x y)
    (hx : ¬ stabilizer G x ≤ stabilizer G y) (hy : ¬ stabilizer G y ≤ stabilizer G x) :
    (stabilizer G y).relIndex (stabilizer G x) = 2 := by
  obtain ⟨a, ha, hna⟩ := Set.not_subset.mp hx
  obtain ⟨c, hc, hnc⟩ := Set.not_subset.mp hy
  simp only [SetLike.mem_coe, mem_stabilizer_iff] at ha hc hna hnc
  apply relIndex_eq_two_iff_exists_notMem_and'.mpr
  refine ⟨a⁻¹, (stabilizer G x).inv_mem ha,
    fun h ↦ hna ((stabilizer G y).inv_mem_iff.mp h), ?_⟩
  intro b hb
  rw [mem_stabilizer_iff] at hb
  by_contra! h
  apply hp.no_three_two (D.edgeSide x y) a b c
  · rw [hi.smul_edgeSide, ha]
    exact t.disjoint_edgeSide he (ha ▸ (hi a _ _).mpr he) (Ne.symm hna)
  · rw [hi.smul_edgeSide, hb]
    exact t.disjoint_edgeSide he (hb ▸ (hi b _ _).mpr he) (Ne.symm h.2)
  · rw [hi.smul_edgeSide, hi.smul_edgeSide, ha, hb]
    refine t.disjoint_edgeSide (ha ▸ (hi a _ _).mpr he) (hb ▸ (hi b _ _).mpr he) ?_
    intro e
    apply h.1
    rw [mem_stabilizer_iff, mul_smul, ← e, inv_smul_smul]
  · rw [t.compl_edgeSide he, hi.smul_edgeSide, hc]
    exact t.disjoint_edgeSide he.symm (hc ▸ (hi c _ _).mpr he.symm) (Ne.symm hnc)

end SimpleGraph

namespace BassSerre

variable {G : Type*} [Group G] (A B : Subgroup G)

/-- Both factors are proper over their intersection. The common subgroup
must be amenable and have index two on both sides. -/
theorem amenable_iff_of_incomparable (hs : A ⊔ B = ⊤) (t : (graph A B).IsTree)
    (ha : ¬ A ≤ B) (hb : ¬ B ≤ A) :
    HasInvariantProbability G G ↔
      HasInvariantProbability ↥(A ⊓ B) ↥(A ⊓ B) ∧ B.relIndex A = 2 ∧ A.relIndex B = 2 := by
  constructor
  · intro h
    have hl : stabilizer G (left A B 1) = A := by
      ext g
      rw [mem_stabilizer_iff, smul_left, mul_one, eq_comm, left_eq, inv_one, one_mul]
    have hr : stabilizer G (right A B 1) = B := by
      ext g
      rw [mem_stabilizer_iff, smul_right, mul_one, eq_comm, right_eq, inv_one, one_mul]
    have hV := h.of_group (left A B 1)
    have hx := t.stabilizer_relIndex_of_probability (invariant A B) hV (adj A B 1)
    have hy := t.stabilizer_relIndex_of_probability (invariant A B) hV (adj A B 1).symm
    rw [hl, hr] at hx hy
    exact ⟨h.of_injective _ (subtype_injective _), hx ha hb, hy hb ha⟩
  · rintro ⟨hc, h₁, h₂⟩
    exact hc.of_two_index_two hs inf_le_left inf_le_right
      ((inf_relIndex_left A B).trans h₁) ((inf_relIndex_right A B).trans h₂)

/-- The comparable cases reduce to the larger factor. Otherwise both indices
must be two. Relative indices are zero for infinite coset spaces. -/
theorem amenable_iff (hs : A ⊔ B = ⊤) (t : (graph A B).IsTree) :
    HasInvariantProbability G G ↔
      HasInvariantProbability A A ∧ HasInvariantProbability B B ∧
      (B.relIndex A = 1 ∨ A.relIndex B = 1 ∨ B.relIndex A = 2 ∧ A.relIndex B = 2) := by
  rw [relIndex_eq_one, relIndex_eq_one]
  constructor
  · intro h
    refine ⟨h.of_injective _ A.subtype_injective, h.of_injective _ B.subtype_injective, ?_⟩
    by_cases ha : A ≤ B
    · exact Or.inl ha
    by_cases hb : B ≤ A
    · exact Or.inr (Or.inl hb)
    exact Or.inr (Or.inr (((amenable_iff_of_incomparable A B hs t ha hb).mp h).2))
  · rintro ⟨ha, hb, h | h | ⟨hi, hj⟩⟩
    · rw [sup_eq_right.mpr h] at hs
      rw [hs] at hb
      exact hb.of_injective (topEquiv (G := G)).symm.toMonoidHom
        (topEquiv (G := G)).symm.injective
    · rw [sup_eq_left.mpr h] at hs
      rw [hs] at ha
      exact ha.of_injective (topEquiv (G := G)).symm.toMonoidHom
        (topEquiv (G := G)).symm.injective
    · have hc := ha.of_injective _ (inclusion_injective (show A ⊓ B ≤ A from inf_le_left))
      exact hc.of_two_index_two hs inf_le_left inf_le_right
        ((inf_relIndex_left A B).trans hi) ((inf_relIndex_right A B).trans hj)

end BassSerre
