/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Ends.InfiniteMorse
import GGT.Examples.CliqueSpeed
import GGT.Examples.StarBall
import GGT.Examples.LineAutomorphisms
import GGT.Metric.MedianProduct
import GGT.Metric.Hyperbolicity
import GGT.Tree.Hyperbolicity

/-!
# Positive and negative tests for visibility in median graphs

**Source.** Compare Beyrer and Fioravanti,
[Proposition 2.8](https://arxiv.org/pdf/1810.08087#page=16),
for the passage from CAT(0) rays to combinatorial rays in finite dimension.
-/

open SimpleGraph Filter SimpleGraph.WallDual

namespace CliqueChain

example (C : ℕ) : ¬ graph.HasThinTriangles C := by
  intro h
  have hv : direction.QuasiVisible := by
    refine (BallEnd.quasiVisible_iff (Simplex.connected base)).mpr ⟨level, embedding, fun k ↦ ?_⟩
    exact (eventually_ge_atTop k).mono fun _ hn ↦ reaches hn
  have g := Simplex.median base
  have he := (g.visible_iff_quasiVisible h).mpr hv
  obtain ⟨p, _⟩ := (Boundary.exists_iff_visible (Simplex.walls base) g direction).mpr he
  exact empty_boundary.false p

example : ¬ graph.IsGromovSequence root level := by
  intro h
  have g := Simplex.median base
  have he : direction.Visible :=
    h.visible g.connected (fun x y z ↦ (g.median x y z).exists) g.finite_vertexInterval
      (fun k ↦ (eventually_ge_atTop k).mono fun _ hn ↦ reaches hn)
  obtain ⟨p, _⟩ := (Boundary.exists_iff_visible (Simplex.walls base) g direction).mpr he
  exact empty_boundary.false p

end CliqueChain

open PeriodicLine

example (a : (line □ starGraph (0 : ℕ)).BallEnd (0, 0)) : a.Visible := by
  have g := isTree.isMedianGraph
  have gs := g.boxProd (isTree_starGraph (0 : ℕ)).isMedianGraph
  have h := connected.hasThinTriangles_of_bound isTree.hasGromovProductBound
  have hf := StarProduct.quasiIsometry_fst connected (0 : ℕ)
  obtain ⟨C, hC⟩ := gs.connected.thin_of_embedding connected h (f := Prod.fst) hf.1
  obtain ⟨b, hb⟩ := gs.connected.exists_mapsBallEnd_of_embedding connected 0
    (f := Prod.fst) hf.1 a
  apply (hb.visible_iff_of_quasiIsometry gs g hC h hf).mpr
  have hu := (connected.escapesBalls_iff_undominated 0 b.toEnd).mp
    (connected.escapesBalls 0 b.toEnd)
  obtain ⟨p, hp⟩ := Boundary.exists_toBallEnd (g.isWallMap_edgeSides 0) g b hu
  exact (Boundary.exists_iff_visible (g.isWallMap_edgeSides 0) g b).mp ⟨p, hp⟩

example {V : Type*} {D : SimpleGraph V} (c : D.Connected) (o : V) (r s : ℕ → V)
    (hr : D.IsGromovSequence o r) (hs : D.IsGromovSequence o s)
    (h : D.SharesProducts o r s) :
    ∃ a : D.BallEnd o, ∀ m, ∀ᶠ n in atTop, r n ∈ (a.part m).supp ∧ s n ∈ (a.part m).supp := by
  obtain ⟨a, ha, _⟩ := hr.exists_ballEnd c
  obtain ⟨b, hb, _⟩ := hs.exists_ballEnd c
  have := h.ballEnd_eq c ha hb
  subst b
  exact ⟨a, fun m ↦ (ha m).and (hb m)⟩

/-- The samples have speed two. Start the geodesic at an arbitrary integer. -/
example (o : ℤ) :
    ∃ (B : ℕ) (s : ℕ → ℤ), s 0 = o ∧ (∀ n, line.Adj (s n) (s (n + 1))) ∧
      (∀ n, line.dist o (s n) = n) ∧
      (∀ k, ∃ i : ℕ, line.dist (s k) (2 * (i : ℤ)) ≤ B) ∧
      ∀ i : ℕ, line.dist (2 * (i : ℤ)) (s (line.dist o (2 * (i : ℤ)))) ≤ 2 * B := by
  let r (n : ℕ) := 2 * (n : ℤ)
  have hd (i j : ℕ) : line.dist (r i) (r j) = (2 * (j : ℤ) - 2 * (i : ℤ)).natAbs :=
    geodesic.dist _ _
  have hr (n : ℕ) : line.IsQuasiGeodesic 2 n r := by
    constructor
    · intro i _
      rw [hd]
      omega
    · intro i j _ _
      rw [hd]
      omega
  have g := isTree.isMedianGraph
  have ht := connected.hasThinTriangles_of_bound isTree.hasGromovProductBound
  obtain ⟨B, hB⟩ := connected.infinite_morse ht (fun x y z ↦ (g.median x y z).exists)
    g.finite_vertexInterval 2 (line.dist (r 0) o)
  exact ⟨B, hB o r le_rfl hr⟩

example (n : ℕ) : line.dist (2 * (n : ℤ)) n = n := by
  have h : line.dist (2 * (n : ℤ)) n = ((n : ℤ) - 2 * n).natAbs := geodesic.dist _ _
  omega
