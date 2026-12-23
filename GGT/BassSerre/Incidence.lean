/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.CosetGraph

/-!
# Edge labels and valences in the coset graph

**Source.** *Groups acting on trees*,
[Theorem 4.7](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf).
The equivalences describe neighbour sets also when the index is infinite.
-/

@[expose] public section

namespace BassSerre

open SimpleGraph

variable {G : Type*} [Group G]

noncomputable def quotientEquiv {X : Type*} (H : Subgroup G) (f : G → X)
    (he : ∀ x y, f x = f y ↔ x⁻¹ * y ∈ H) (hs : Function.Surjective f) :
    (G ⧸ H) ≃ X := by
  let F : (G ⧸ H) → X :=
    Quotient.lift f fun x y h ↦ (he x y).mpr (QuotientGroup.leftRel_apply.mp h)
  apply Equiv.ofBijective F
  constructor
  · intro x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    exact fun h ↦ QuotientGroup.eq.mpr ((he a b).mp h)
  · intro z
    obtain ⟨x, rfl⟩ := hs z
    exact ⟨x, rfl⟩

variable (A B : Subgroup G)

/-- The edge labelled by the coset of `g` joins `gA` and `gB`. -/
noncomputable def edgeEquiv : (G ⧸ (A ⊓ B : Subgroup G)) ≃ (graph A B).edgeSet := by
  refine quotientEquiv _ (fun g ↦ ⟨edge A B g, adj A B g⟩) ?_ ?_
  · intro g h
    exact Subtype.ext_iff.trans (edge_eq A B g h)
  · rintro ⟨e, he⟩
    obtain ⟨g, hg⟩ := exists_edge A B he
    exact ⟨g, Subtype.ext hg⟩

/-- Neighbours of `gA` are the cosets `gaB`, with repetitions removed. -/
noncomputable def leftNeighbors (g : G) :
    (A ⧸ B.subgroupOf A) ≃ (graph A B).neighborSet (left A B g) := by
  have ha (a : A) : left A B (g * a.val) = left A B g :=
    ((left_eq A B _ _).mpr (by simp)).symm
  refine quotientEquiv _ (fun a : A ↦ ⟨right A B (g * a.val), ?_⟩) ?_ ?_
  · exact (ha a) ▸ adj A B (g * a.val)
  · intro a b
    rw [Subtype.mk.injEq, right_eq, Subgroup.mem_subgroupOf]
    simp [mul_assoc]
  · rintro ⟨_, x, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · exact ⟨⟨_, (left_eq A B _ _).mp h⟩, Subtype.ext (by dsimp; rw [mul_inv_cancel_left])⟩
    · cases h

/-- Neighbours of `gB` are the cosets `gbA`, with repetitions removed. -/
noncomputable def rightNeighbors (g : G) :
    (B ⧸ A.subgroupOf B) ≃ (graph A B).neighborSet (right A B g) := by
  have hb (b : B) : right A B (g * b.val) = right A B g :=
    ((right_eq A B _ _).mpr (by simp)).symm
  refine quotientEquiv _ (fun b : B ↦ ⟨left A B (g * b.val), ?_⟩) ?_ ?_
  · exact (hb b) ▸ (adj A B (g * b.val)).symm
  · intro a b
    rw [Subtype.mk.injEq, left_eq, Subgroup.mem_subgroupOf]
    simp [mul_assoc]
  · rintro ⟨_, x, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · cases h
    · exact ⟨⟨_, (right_eq A B _ _).mp h⟩, Subtype.ext (by dsimp; rw [mul_inv_cancel_left])⟩

end BassSerre
