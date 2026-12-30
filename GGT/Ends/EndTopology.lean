/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Cayley
public import GGT.Ends.Diagonal
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Homeomorph.Defs

/-!
# The topology on graph ends

**Sources.** [Kurkofka and Pitz, §2.1, p. 4](https://arxiv.org/pdf/2111.12670#page=4)
give the clopen basis. We use compatible components and adapt
Druţu and Kapovich,
[Definition 9.8 and Exercise 9.9](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=310)
and [Proposition 9.18](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=314)
to finite vertex cuts. Open the scope `SimpleGraph.EndTopology` for this topology.
-/

@[expose] public section

open Opposite Set Topology

namespace SimpleGraph

variable {V W : Type*} {D : SimpleGraph V} {E : SimpleGraph W}

/-- Ends choosing the same component as `e` outside `K`. -/
def endCylinder (e : D.end) (K : Finset V) : Set D.end :=
  {d | d.val (op K) = e.val (op K)}

theorem endCylinder_anti (e : D.end) : Antitone (endCylinder e) :=
  fun _ _ h d hd ↦ end_eq_of_subset (e := d) (d := e) h hd

namespace EndTopology

/-- Agreement at one finite cut defines a basic neighbourhood. -/
scoped instance topology : TopologicalSpace D.end where
  IsOpen U := ∀ e ∈ U, ∃ K : Finset V, endCylinder e K ⊆ U
  isOpen_univ := fun _ _ ↦ ⟨∅, subset_univ _⟩
  isOpen_inter := by
    classical
    intro U T hU hT e he
    obtain ⟨K, hk⟩ := hU e he.1
    obtain ⟨L, hl⟩ := hT e he.2
    exact ⟨K ∪ L, subset_inter ((endCylinder_anti e Finset.subset_union_left).trans hk)
      ((endCylinder_anti e Finset.subset_union_right).trans hl)⟩
  isOpen_sUnion := by
    intro S hS e he
    obtain ⟨U, hU, hu⟩ := he
    obtain ⟨K, hk⟩ := hS U hU e hu
    exact ⟨K, hk.trans (subset_sUnion_of_mem hU)⟩

end EndTopology

open scoped EndTopology

theorem isOpen_ends_iff {U : Set D.end} :
    IsOpen U ↔ ∀ e ∈ U, ∃ K : Finset V, endCylinder e K ⊆ U := Iff.rfl

theorem isClopen_endCylinder (e : D.end) (K : Finset V) : IsClopen (endCylinder e K) := by
  constructor
  · apply isOpen_compl_iff.mp
    refine isOpen_ends_iff.mpr fun d hd ↦ ⟨K, fun a ha h ↦ hd ?_⟩
    exact Eq.trans (Eq.symm ha) h
  · exact isOpen_ends_iff.mpr fun d hd ↦ ⟨K, fun _ ha ↦ Eq.trans ha hd⟩

theorem mem_nhds_end_iff {e : D.end} {U : Set D.end} :
    U ∈ 𝓝 e ↔ ∃ K : Finset V, endCylinder e K ⊆ U := by
  constructor
  · intro h
    obtain ⟨T, ht, ho, he⟩ := mem_nhds_iff.mp h
    obtain ⟨K, hk⟩ := isOpen_ends_iff.mp ho e he
    exact ⟨K, hk.trans ht⟩
  · rintro ⟨K, hk⟩
    exact Filter.mem_of_superset ((isClopen_endCylinder e K).isOpen.mem_nhds rfl) hk

namespace EndTopology

scoped instance totallySeparated : TotallySeparatedSpace D.end := by
  refine totallySeparatedSpace_iff_exists_isClopen.mpr fun e d h ↦ ?_
  obtain ⟨K, hk⟩ := exists_disjoint_components h
  refine ⟨endCylinder e K, isClopen_endCylinder e K, rfl, fun he ↦ ?_⟩
  obtain ⟨x, hx⟩ := (d.val (op K)).nonempty
  change d.val (op K) = e.val (op K) at he
  exact Set.disjoint_left.mp hk (he ▸ hx) hx

end EndTopology

theorem Connected.compactSpace_ends [D.LocallyFinite] (c : D.Connected) :
    CompactSpace D.end := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun u _ ↦ ?_⟩
  obtain ⟨e, he⟩ := c.exists_ultrafilter_end u id
  refine ⟨e, mem_univ _, fun U hU ↦ ?_⟩
  obtain ⟨K, hk⟩ := mem_nhds_end_iff.mp hU
  exact (he K).mono fun _ h ↦ hk h

/-- The source cut may depend on the end. A common vertex detects agreement
at the prescribed target cut. -/
theorem MapsEnd.continuous {f : V → W} {F : D.end → E.end}
    (h : ∀ e, MapsEnd f e (F e)) : Continuous F := by
  refine continuous_def.mpr fun U hu ↦ isOpen_ends_iff.mpr fun e he ↦ ?_
  obtain ⟨K, hk⟩ := isOpen_ends_iff.mp hu (F e) he
  obtain ⟨L, hl⟩ := h e K
  refine ⟨L, fun d hd ↦ hk ?_⟩
  obtain ⟨M, hm⟩ := h d K
  obtain ⟨x, hx, hx'⟩ := end_common_vertex d M L
  change d.val (op L) = e.val (op L) at hd
  rw [hd] at hx'
  exact (hm hx).choose_spec.symm.trans (hl hx').choose_spec

/-- A quasi-isometric embedding gives a continuous map, possibly identifying ends. -/
theorem Connected.exists_continuous_end_map (c : D.Connected) (d : E.Connected)
    [D.LocallyFinite] {f : V → W}
    (hf : let := c.vertexMetric; let := d.vertexMetric; Metric.QuasiIsometricEmbedding f) :
    ∃ F : D.end → E.end, Continuous F ∧ ∀ e, MapsEnd f e (F e) := by
  choose F hF using c.exists_mapsEnd_of_embedding d hf
  exact ⟨F, MapsEnd.continuous hF, hF⟩

/-- A quasi-isometry of connected locally finite graphs gives a homeomorphism of ends. -/
theorem Connected.exists_ends_homeomorph (c : D.Connected) (d : E.Connected)
    [D.LocallyFinite] [E.LocallyFinite] {f : V → W}
    (hf : let := c.vertexMetric; let := d.vertexMetric; Metric.QuasiIsometry f) :
    ∃ F : D.end ≃ₜ E.end, ∀ e, MapsEnd f e (F e) := by
  let := c.compactSpace_ends
  obtain ⟨F, hF⟩ := c.exists_ends_equiv d hf
  have h : Continuous F := MapsEnd.continuous hF
  exact ⟨F.toHomeomorphOfContinuousClosed h h.isClosedMap, hF⟩

end SimpleGraph

open SimpleGraph
open scoped SimpleGraph.EndTopology

/-- Changing finite generating families preserves the topology as well as the set of ends. -/
theorem Group.Generators.changeGenerators_ends_homeomorph {G ι κ : Type*} [Group G]
    [Finite ι] [Finite κ] (P : Group.Generators G ι) (Q : Group.Generators G κ) :
    ∃ F : (mulCayley (range P.val)).end ≃ₜ (mulCayley (range Q.val)).end,
      ∀ e, MapsEnd id e (F e) := by
  let := P.mulCayley_locallyFinite
  let := Q.mulCayley_locallyFinite
  apply P.mulCayley_connected.exists_ends_homeomorph Q.mulCayley_connected
  rw [P.mulCayley_vertexMetric, Q.mulCayley_vertexMetric]
  exact P.isQuasiIsometry_id Q
