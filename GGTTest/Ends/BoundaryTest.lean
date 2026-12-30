/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Ends.BoundaryMap
import GGT.Examples.StarBall
import GGT.Examples.CliqueChain
import GGT.Examples.LineAutomorphisms
import GGT.Metric.MedianProduct
import GGT.Tree.Hyperbolicity

/-!
# Testing the generated equivalence and transport to ball directions

**Sources.** Buckley and Kokkendorff, [§1.5, p. 5](https://mural.maynoothuniversity.ie/id/eprint/1571/1/SBFloyd.pdf#page=5),
and Gouëzel, [§16](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=105).
-/

open SimpleGraph PeriodicLine

set_option linter.privateModule false

namespace ProductTests

abbrev grid := line □ line

theorem formula (x y : ℤ × ℤ) :
    grid.dist x y = (y.1 - x.1).natAbs + (y.2 - x.2).natAbs :=
  (connected.dist_boxProd connected x y).trans
    (congrArg₂ Nat.add (geodesic.dist _ _) (geodesic.dist _ _))

def east : grid.GromovSeq (0, 0) := by
  refine ⟨fun i ↦ (i, 0), fun k ↦ ⟨k + 1, fun i hi j hj ↦ ?_⟩⟩
  simp only [formula]
  omega

def north : grid.GromovSeq (0, 0) := by
  refine ⟨fun i ↦ (0, i), fun k ↦ ⟨k + 1, fun i hi j hj ↦ ?_⟩⟩
  simp only [formula]
  omega

def diagonal : grid.GromovSeq (0, 0) := by
  refine ⟨fun i ↦ (i, i), fun k ↦ ⟨k + 1, fun i hi j hj ↦ ?_⟩⟩
  simp only [formula]
  omega

theorem grid_example :
    GromovBoundary.mk east = GromovBoundary.mk north ∧
      ¬ grid.SharesProducts (0, 0) east.val north.val := by
  have h₁ : grid.SharesProducts (0, 0) east.val diagonal.val := by
    refine fun k ↦ ⟨k + 1, fun i hi j hj ↦ ?_⟩
    simp only [formula, east, diagonal]
    omega
  have h₂ : grid.SharesProducts (0, 0) diagonal.val north.val := by
    refine fun k ↦ ⟨k + 1, fun i hi j hj ↦ ?_⟩
    simp only [formula, diagonal, north]
    omega
  refine ⟨(GromovBoundary.sound h₁).trans (GromovBoundary.sound h₂), fun h ↦ ?_⟩
  obtain ⟨N, hN⟩ := h 0
  have hh := hN N le_rfl N le_rfl
  simp only [formula, east, north] at hh
  omega

example : ∃ F : (line □ starGraph (0 : ℕ)).GromovBoundary (0, 0) ≃ line.GromovBoundary 0,
    ∀ b, MapsBallEnd Prod.fst (b.toBallEnd (connected.boxProd (connected_starGraph 0)))
      ((F b).toBallEnd connected) := by
  have ht := connected.hasThinTriangles_of_bound isTree.hasGromovProductBound
  have c := connected.boxProd (connected_starGraph (0 : ℕ))
  have hf := StarProduct.quasiIsometry_fst connected (0 : ℕ)
  exact ⟨Equiv.ofBijective _ (GromovBoundary.map_bijective c connected ht 0 hf),
    fun b ↦ GromovBoundary.mapsBallEnd c connected ht hf.1 0 b⟩

end ProductTests

open SimpleGraph.WallDual

namespace CliqueChain

example : IsEmpty (graph.GromovBoundary root) := by
  have g := Simplex.median base
  refine ⟨fun b ↦ ?_⟩
  obtain ⟨r, _, h₀, ha, hd⟩ := GromovBoundary.exists_ray g.connected
    (fun x y z ↦ (g.median x y z).exists) g.finite_vertexInterval b
  have hv : ((GromovBoundary.mk r).toBallEnd g.connected).Visible :=
    ⟨r.val, h₀, ha, hd, GromovBoundary.reaches g.connected r⟩
  obtain ⟨p, _⟩ := (Boundary.exists_iff_visible (Simplex.walls base) g _).mpr hv
  exact empty_boundary.false p

end CliqueChain
