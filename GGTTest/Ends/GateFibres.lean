/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Ends.GateFibres
import GGT.Examples.GridGateEnd
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# When an end test cannot see an infinite fibre

**Sources.** Mathlib's [star](https://github.com/leanprover-community/mathlib4)
(`Mathlib/Combinatorics/SimpleGraph/Star.lean`) supplies the infinite-degree test.
Compare Bürger and Kurkofka,
[Part III, preprint Lemma 3.5](https://arxiv.org/pdf/2004.00592#page=12),
for finite branch sets.
-/

open SimpleGraph Set SimpleGraph.WallDual

example : ∀ x : ℕ, (starGraph 0).IsGate {0} x 0 := by
  intro x
  refine ⟨rfl, fun y hy ↦ ?_⟩
  rw [mem_singleton_iff.mp hy, (connected_starGraph _).mem_vertexInterval]
  simp

example : {x : ℕ | (fun _ : ℕ ↦ (0 : ℕ)) x = 0}.Infinite := by
  simpa using (Set.infinite_univ : (univ : Set ℕ).Infinite)

example (e : (starGraph (0 : ℕ)).end) : False := by
  let K : Finset ℕ := {0}
  obtain ⟨x, hx⟩ := (end_component_infinite e K).nonempty
  apply end_component_infinite e K
  apply (Set.finite_singleton x).subset
  intro y hy
  have eq := ComponentCompl.eq_of_mem (D := starGraph 0) (K := (K : Set ℕ)) id
    (fun a b ha hb h ↦ by
      rcases (starGraph_adj.mp h).2 with h | h
      · exact (ha (Finset.mem_singleton.mpr h)).elim
      · exact (hb (Finset.mem_singleton.mpr h)).elim) hy hx
  exact eq

open AxialGrid

example : ¬ ∀ e : AxialGrid.graph.end, MapsEnd (fun x ↦ horizontal x.1) e e := by
  let : AxialGrid.graph.LocallyFinite := fun x ↦ by
    have hf (n : ℤ) : (PeriodicLine.line.neighborSet n).Finite := Set.toFinite _
    have h : (AxialGrid.graph.neighborSet x).Finite := by
      rw [AxialGrid.graph, neighborSet_boxProd]
      exact ((hf _).prod (finite_singleton _)).union ((finite_singleton _).prod (hf _))
    exact h.fintype
  intro h
  have hf := (IsGate.mapsEnd_iff isMedianGraph.connected horizontal_gate).mp h
  have hb := (Boundary.gateRow_notMem_iff gridWalls_exact isMedianGraph horizontal_gate).mpr hf
  exact hb north ⟨(0, 0), project_north.symm⟩
