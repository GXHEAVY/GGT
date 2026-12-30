/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Ends.WallFibre
import GGT.Ends.WallLimit
import GGT.Ends.SectorDepth
import GGT.Examples.GridGateEnd
import GGT.Examples.StarBall
import GGT.Tree.Hyperbolicity
import GGT.Metric.Hyperbolicity

/-!
# Fibres in products and the cube of finite subsets

**Source.** Compare Oyakawa,
[Lemmas 5.3 and 5.4](https://arxiv.org/pdf/2509.04613v2#page=21).
-/

open SimpleGraph Set SimpleGraph.WallDual PeriodicLine
open scoped symmDiff

set_option linter.privateModule false

namespace FiniteSupportCube

example (ι : Type*) [Infinite ι] [DecidableEq ι] :
    ∃! _x : (graph ι).GromovBoundary ∅, True := by
  refine ⟨(allPositive ι).toGromov (walls ι) (median ι) ∅, trivial, fun y _ ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Boundary.toGromov_surjective (walls ι) (median ι) ∅ y
  apply Boundary.toGromov_eq_of_infinite
  change ((b.val ∆ ((∅ : Finset ι) : Set ι)) ∩ (univ ∆ ((∅ : Finset ι) : Set ι))).Infinite
  simpa [Set.symmDiff_def] using infinite_support b

end FiniteSupportCube

namespace AxialGrid

example :
    eastChoice.toGromov gridWalls_exact isMedianGraph (0, 0) =
      northEast.toGromov gridWalls_exact isMedianGraph (0, 0) ∧
    (eastChoice.val ∆ northEast.val).Infinite := by
  constructor
  · apply Boundary.toGromov_eq_of_infinite
    refine ((forward_infinite 0).image (Sum.inl_injective (β := ℤ)).injOn).mono ?_
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨hi, hi⟩
  · refine ((forward_infinite 0).image (Sum.inr_injective (α := ℤ)).injOn).mono ?_
    rintro _ ⟨i, hi, rfl⟩
    change i ∈ thresholds 0 ∆ univ
    rwa [symmDiff_comm]

end AxialGrid

namespace StarFibres

abbrev graph := line □ starGraph (0 : ℕ)
abbrev rows := (starGraph (0 : ℕ)).edgeWalls 0
abbrev labels := productWalls thresholds rows

def east (i : ℕ) : Boundary labels :=
  ⟨sumRow univ (rows i), forward_consistent.boxProd
    (show Consistent rows (rows i) from fun _ _ ↦ ⟨i, Iff.rfl, Iff.rfl⟩),
    fun h ↦ forward_missing (sumRow_mem_range.mp h).1⟩

theorem distinct : Function.Injective east := by
  intro i j he
  apply ((isTree_starGraph (0 : ℕ)).isWallMap_edgeWalls 0).injective (connected_starGraph _)
  exact Set.ext fun a ↦ Set.ext_iff.mp (congrArg Subtype.val he) (.inr a)

theorem finite (i j : ℕ) : ((east i).val ∆ (east j).val).Finite := by
  have h := (isTree_starGraph (0 : ℕ)).isWallMap_edgeWalls 0
  refine (((h.count (connected_starGraph 0 i j)).1).image
    (Sum.inr : _ → ℤ ⊕ _)).subset ?_
  rintro (a | a) ha
  · change a ∈ (univ : Set ℤ) ∆ univ at ha
    simp at ha
  · exact ⟨a, ha, rfl⟩

example : ∃ x : graph.GromovBoundary (0, 0),
    {b : Boundary labels | b.toGromov
      (isWallMap_thresholds.boxProd ((isTree_starGraph 0).isWallMap_edgeWalls 0)
        connected (connected_starGraph 0))
      (isTree.isMedianGraph.boxProd (isTree_starGraph 0).isMedianGraph) (0, 0) = x}.Infinite := by
  have g := isTree.isMedianGraph.boxProd (isTree_starGraph (0 : ℕ)).isMedianGraph
  have h := isWallMap_thresholds.boxProd ((isTree_starGraph 0).isWallMap_edgeWalls 0)
    connected (connected_starGraph (0 : ℕ))
  refine ⟨(east 0).toGromov h g (0, 0), (Set.infinite_range_of_injective distinct).mono ?_⟩
  rintro _ ⟨i, rfl⟩
  exact Boundary.toGromov_eq_of_finite h g (finite i 0) _

example : ∃ C, graph.HasThinTriangles C := by
  have c := connected.boxProd (connected_starGraph (0 : ℕ))
  have ht := connected.hasThinTriangles_of_bound isTree.hasGromovProductBound
  exact c.thin_of_embedding connected ht (f := Prod.fst)
    (StarProduct.quasiIsometry_fst connected (0 : ℕ)).1

example (i j : ℕ) {C : ℕ} (ht : graph.HasThinTriangles C) :
    ((east i).val ∆ (east j).val).ncard ≤ C := by
  have g := isTree.isMedianGraph.boxProd (isTree_starGraph (0 : ℕ)).isMedianGraph
  have h := isWallMap_thresholds.boxProd ((isTree_starGraph 0).isWallMap_edgeWalls 0)
    connected (connected_starGraph (0 : ℕ))
  exact Boundary.ncard_le_of_toGromov_eq h g ht
    (Boundary.toGromov_eq_of_finite h g (finite i j) (0, 0))

end StarFibres
