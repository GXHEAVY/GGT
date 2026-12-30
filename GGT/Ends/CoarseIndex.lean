/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


public import GGT.Ends.CosetIntersection
public import Mathlib.GroupTheory.Commensurable

/-!
# Coarse containment and relative index

**Sources.** Mosher, Sageev and Whyte,
[Corollary 2.4](https://arxiv.org/pdf/math/0405237#page=17),
identify the coarse inclusion relation on subgroups. Conner and Mihalik,
[Corollary 5](https://arxiv.org/pdf/0912.5357#page=5),
characterise the commensurator by distances between cosets.
-/

@[expose] public section

open Set SimpleGraph Subgroup
open scoped Pointwise

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι) [Finite ι]
    (A B : Subgroup G)

theorem coarselyContained_iff_finiteRelIndex :
    (mulCayley (range P.val)).CoarselyContained (A : Set G) B ↔ B.IsFiniteRelIndex A := by
  rw [isFiniteRelIndex_iff_finiteIndex, finiteIndex_iff_finite_quotient]
  constructor
  · intro h
    obtain ⟨R, hr⟩ := P.coarselyContained_inf (H := A) (.of_subset Set.Subset.rfl) h
    let S := A.subtype ⁻¹' {g | P.wordLength g ≤ R}
    have : Finite S := ((P.finite_wordBall R).preimage A.subtype_injective.injOn).to_subtype
    apply Finite.of_surjective (fun s : S ↦ (↑s.val : A ⧸ B.subgroupOf A))
    intro q
    let x : A := q.out
    obtain ⟨y, hy, hd⟩ := hr (x.val)⁻¹ (A.inv_mem x.property)
    rw [P.mulCayley_dist, inv_inv] at hd
    refine ⟨⟨⟨x.val * y, A.mul_mem x.property hy.1⟩, hd⟩, ?_⟩
    apply Eq.trans _ (Quotient.out_eq q)
    symm
    apply QuotientGroup.eq.mpr
    change x.val⁻¹ * (x.val * y) ∈ B
    rw [inv_mul_cancel_left]
    exact hy.2
  · intro h
    obtain ⟨R, hr⟩ := (finite_range fun q : A ⧸ B.subgroupOf A ↦
      P.wordLength q.out.val).bddAbove
    refine ⟨R, fun x hx ↦ ?_⟩
    let a : A := ⟨x⁻¹, A.inv_mem hx⟩
    let q : A ⧸ B.subgroupOf A := a
    have he : a⁻¹ * q.out ∈ B.subgroupOf A := QuotientGroup.eq.mp (Quotient.out_eq q).symm
    change (x⁻¹)⁻¹ * q.out.val ∈ B at he
    rw [inv_inv] at he
    refine ⟨_, he, ?_⟩
    rw [P.mulCayley_dist, inv_mul_cancel_left]
    exact hr (mem_range_self q)

theorem coarselyEqual_iff_commensurable :
    (mulCayley (range P.val)).CoarselyEqual (A : Set G) B ↔ A.Commensurable B := by
  rw [CoarselyEqual, P.coarselyContained_iff_finiteRelIndex,
    P.coarselyContained_iff_finiteRelIndex, Commensurable, and_comm]

theorem coarselyEqual_coset_iff (g : G) :
    (mulCayley (range P.val)).CoarselyEqual (g • (A : Set G)) A ↔
      g ∈ Commensurable.commensurator A := by
  rw [Commensurable.commensurator_mem_iff, ← P.coarselyEqual_iff_commensurable]
  have h := P.coset_coarselyEqual g A
  exact ⟨fun he ↦ h.symm.trans he P.mulCayley_connected,
    fun he ↦ h.trans he P.mulCayley_connected⟩

end Group.Generators
