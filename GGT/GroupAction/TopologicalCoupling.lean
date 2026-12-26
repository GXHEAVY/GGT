/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.Coupling
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Compactness.LocallyCompact

/-!
# From topological to set-theoretic couplings

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definition 4.5.5 and Theorem 4.5.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=124).
We use two commuting left actions, converting the right action by inversion.
Compact orbit spaces give a common compact set meeting all orbits.
-/

@[expose] public section

open Set Group

namespace MulAction

variable {G H X : Type*} [Group G] [Group H] [TopologicalSpace X] [MulAction G X] [MulAction H X]

/-- A topological coupling, with properness in the compact-set sense. -/
def TopologicalCoupling (G H X : Type*) [Group G] [Group H] [TopologicalSpace X]
    [MulAction G X] [MulAction H X] : Prop :=
  Nonempty X ∧ LocallyCompactSpace X ∧ SMulCommClass G H X ∧
    ContinuousConstSMul G X ∧ ContinuousConstSMul H X ∧
    ProperlyDiscontinuousSMul G X ∧ ProperlyDiscontinuousSMul H X ∧
    CompactSpace (orbitRel.Quotient G X) ∧ CompactSpace (orbitRel.Quotient H X)

/-- Compactness of the quotient gives a compact set meeting each orbit. -/
theorem exists_compact_meeting_orbits (G X : Type*) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [WeaklyLocallyCompactSpace X]
    [CompactSpace (orbitRel.Quotient G X)] :
    ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, g • x ∈ K := by
  let q := Quotient.mk (orbitRel G X)
  choose K hk ht using fun x : X ↦ exists_compact_mem_nhds x
  let U (x : X) := q '' interior (K x)
  have ho (x) : IsOpen (U x) :=
    isOpenQuotientMap_quotientMk.isOpenMap _ isOpen_interior
  have hc : univ ⊆ ⋃ x, U x := by
    rintro ⟨x⟩ _
    exact mem_iUnion.mpr ⟨x, x, mem_interior_iff_mem_nhds.mpr (ht x), rfl⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine ⟨⋃ x ∈ F, K x, F.finite_toSet.isCompact_biUnion (fun x _ ↦ hk x), fun y ↦ ?_⟩
  obtain ⟨x, hx, z, hz, he⟩ := mem_iUnion₂.mp (hF (mem_univ (q y)))
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact he))
  exact ⟨g, hg.symm ▸ mem_iUnion₂.mpr ⟨x, hx, interior_subset hz⟩⟩

theorem CouplingSide.of_isCompact (G H : Type*) [Group G] [Group H] [MulAction G X]
    [MulAction H X] [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul H X]
    {K : Set X} (hk : IsCompact K) (hc : ∀ x : X, ∃ h : H, h • x ∈ K) :
    CouplingSide G H K where
  cover := hc
  overlaps := by
    refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := H) hk hk).subset ?_
    rintro h ⟨x, hx, hh⟩
    exact ⟨_, ⟨x, hx, rfl⟩, hh⟩
  moves g := by
    have hf := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := H)
      (hk.image (continuous_const_smul g)) hk
    refine ⟨_, hf, fun x hx ↦ ?_⟩
    obtain ⟨h, hh⟩ := hc (g • x)
    exact ⟨h, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hh⟩, hh⟩

theorem TopologicalCoupling.setCoupling (h : TopologicalCoupling G H X) : SetCoupling G H X := by
  obtain ⟨hx, hl, hc, _, _, _, _, _, _⟩ := h
  obtain ⟨K, hk, hg⟩ := exists_compact_meeting_orbits G X
  obtain ⟨L, hl, hh⟩ := exists_compact_meeting_orbits H X
  refine ⟨hx, hc, K ∪ L, CouplingSide.of_isCompact G H (hk.union hl) ?_,
    CouplingSide.of_isCompact H G (hk.union hl) ?_⟩
  · exact fun x ↦ (hh x).imp fun _ ht ↦ Or.inr ht
  · exact fun x ↦ (hg x).imp fun _ ht ↦ Or.inl ht

theorem TopologicalCoupling.quasiIsometric [FG G] [FG H] (h : TopologicalCoupling G H X) :
    QuasiIsometric G H := h.setCoupling.quasiIsometric

end MulAction
