/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Ends.EndTopology
import GGT.Examples.LineEnds

/-!
# Testing finite cuts and change of generators

**Source.** Druţu and Kapovich,
[Exercise 9.9](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=310)
and [Proposition 9.18](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=314).
The finite graph and the two isolated ends of the line test small spaces.
-/

open SimpleGraph Opposite Topology
open scoped SimpleGraph.EndTopology

variable {V W : Type*} (D : SimpleGraph V) (E : SimpleGraph W)

example : T2Space D.end := inferInstance
example : TotallyDisconnectedSpace D.end := inferInstance

example [Finite V] : IsEmpty D.end :=
  ⟨fun e ↦ end_component_infinite e ∅ (Set.toFinite _)⟩

example (e : D.end) (K L : Finset V) :
    endCylinder e K ∩ endCylinder e L ∈ 𝓝 e := by
  classical
  exact mem_nhds_end_iff.mpr ⟨K ∪ L, Set.subset_inter (endCylinder_anti e Finset.subset_union_left)
    (endCylinder_anti e Finset.subset_union_right)⟩

example (e : PeriodicLine.line.end) :
    ∃ K : Finset ℤ, endCylinder e K = {e} := by
  have : Finite PeriodicLine.line.end :=
    Nat.finite_of_card_ne_zero (by rw [PeriodicLine.card_ends]; decide)
  obtain ⟨K, hk⟩ := mem_nhds_end_iff.mp (isOpen_discrete {e} |>.mem_nhds (Set.mem_singleton e))
  exact ⟨K, Set.Subset.antisymm hk (Set.singleton_subset_iff.mpr rfl)⟩

example (c : D.Connected) (d : E.Connected) [D.LocallyFinite] {f : V → W}
    (hf : let := c.vertexMetric; let := d.vertexMetric; Metric.QuasiIsometricEmbedding f) :
    ∃ F : D.end → E.end, Continuous F ∧ ∀ e, MapsEnd f e (F e) :=
  c.exists_continuous_end_map d hf

example {G ι κ : Type*} [Group G] [Finite ι] [Finite κ]
    (P : Group.Generators G ι) (Q : Group.Generators G κ) :
    ∃ F : (mulCayley (Set.range P.val)).end ≃ₜ (mulCayley (Set.range Q.val)).end,
      ∀ e, MapsEnd id e (F e) :=
  P.changeGenerators_ends_homeomorph Q
