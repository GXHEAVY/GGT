/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.DynamicCriterion
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.DiscreteSubset

/-!
# Uniform lattices in a common locally compact group

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definition 4.5.8 and Corollary 4.5.9](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=126).
We prove proper discontinuity without a separation hypothesis on the ambient group.
-/

@[expose] public section

open Set Filter Topology MulAction

namespace Subgroup

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A discrete subgroup whose left translation action is cocompact. -/
def UniformLattice (S : Subgroup G) : Prop :=
  DiscreteTopology S ∧ CompactSpace (orbitRel.Quotient S G)

variable [IsTopologicalGroup G]

/-- A compact set meets only finitely many members of a discrete subgroup.
Near each point any two members in the same small neighbourhood must coincide. -/
theorem tendsto_cofinite_of_discrete (S : Subgroup G) [DiscreteTopology S] :
    Tendsto S.subtype cofinite (cocompact G) := by
  obtain ⟨U, ho, hu⟩ := isOpen_induced_iff.mp
    (discreteTopology_iff_isOpen_singleton_one.mp (inferInstance : DiscreteTopology S))
  have he : (1 : G) ∈ U := show (1 : S) ∈ Subtype.val ⁻¹' U from hu ▸ mem_singleton _
  refine tendsto_cofinite_cocompact_iff.mpr fun K hk ↦ ?_
  refine hk.induction_on (p := fun A ↦ (S.subtype ⁻¹' A).Finite) (by simp)
    (fun _ _ h ht ↦ ht.subset (preimage_mono h)) (fun _ _ h k ↦ h.union k) ?_
  intro x _
  have hc : Continuous (fun p : G × G ↦ p.1⁻¹ * p.2) :=
    continuous_fst.inv.mul continuous_snd
  have hm := (ho.preimage hc).mem_nhds (x := (x, x)) (by simp [he])
  rw [nhds_prod_eq] at hm
  obtain ⟨V, hv, W, hw, h⟩ := mem_prod_iff.mp hm
  refine ⟨V ∩ W, mem_nhdsWithin_of_mem_nhds (inter_mem hv hw), Set.Subsingleton.finite ?_⟩
  intro a ha b hb
  have hab : a⁻¹ * b ∈ Subtype.val ⁻¹' U := h (show (a.val, b.val) ∈ V ×ˢ W from ⟨ha.1, hb.2⟩)
  rw [hu, mem_singleton_iff] at hab
  exact inv_mul_eq_one.mp hab

/-- Right translations as a left action, kept separate from the default action. -/
@[instance_reducible]
def rightTranslation (T : Subgroup G) : MulAction T G where
  smul t x := x * (t.val)⁻¹
  one_smul x := by
    change x * (1 : G)⁻¹ = x
    simp
  mul_smul a b x := by
    change x * (a.val * b.val)⁻¹ = x * b.val⁻¹ * a.val⁻¹
    rw [mul_inv_rev, mul_assoc]

variable [LocallyCompactSpace G] {S T : Subgroup G}

/-- The ambient group couples the two lattices by left and right translation. -/
theorem UniformLattice.coupling (hs : S.UniformLattice) (ht : T.UniformLattice) :
    Group.HasTopologicalCoupling.{u, u, u} S T := by
  obtain ⟨ds, cs⟩ := hs
  obtain ⟨dt, ct⟩ := ht
  have ps := S.properlyDiscontinuousSMul_of_tendsto_cofinite S.tendsto_cofinite_of_discrete
  have pt := T.properlyDiscontinuousSMul_of_tendsto_cofinite T.tendsto_cofinite_of_discrete
  obtain ⟨K, hk, hm⟩ := exists_compact_meeting_orbits T G
  refine ⟨G, inferInstance, inferInstance, T.rightTranslation, ?_⟩
  let : MulAction T G := T.rightTranslation
  refine ⟨inferInstance, inferInstance, ⟨fun s t x ↦ ?_⟩, inferInstance, ⟨fun t ↦ ?_⟩,
    ps, ⟨?_⟩, cs, compactSpace_of_meets (hk.image continuous_inv) ?_⟩
  · exact (mul_assoc s.val x t.val⁻¹).symm
  · exact continuous_id.mul continuous_const
  · intro A B ha hb
    refine (pt.finite_disjoint_inter_image (ha.image continuous_inv)
      (hb.image continuous_inv)).subset ?_
    rintro t ⟨_, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, hy, ?_⟩
    change (x * t.val⁻¹)⁻¹ = t.val * x⁻¹
    simp
  · intro x
    obtain ⟨t, ht⟩ := hm x⁻¹
    refine ⟨t, _, ht, ?_⟩
    change (t.val * x⁻¹)⁻¹ = x * t.val⁻¹
    simp

theorem UniformLattice.quasiIsometric [Group.FG S] [Group.FG T]
    (hs : S.UniformLattice) (ht : T.UniformLattice) : Group.QuasiIsometric S T :=
  (hs.coupling ht).toSet.quasiIsometric

end Subgroup
