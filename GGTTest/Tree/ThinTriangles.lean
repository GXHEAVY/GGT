/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Detour
public import GGT.Examples.CompleteGraph
public import GGT.Examples.Ladder
public import GGT.Examples.LatticeTriangles
public import GGT.Examples.LineAutomorphisms

/-!
# Thin triangles on the integer line and ladder

**Source.** Gouëzel,
[thin-triangles](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=59).
-/

open SimpleGraph PeriodicLine Metric

example (δ : ℝ) :
    let := (connected.boxProd (connected_top (V := Bool))).vertexMetric
    HasGromovProductBound (ℤ × Bool) δ ↔ 1 ≤ δ :=
  isTree.ladder_bound_iff (a := 0) (b := 1) ((line_adj _ _).mpr (by decide)) δ

example {x y z o : ℤ} (hz : z ∈ line.vertexInterval x y)
    {p : line.Walk x o} {q : line.Walk y o}
    (hp : p.length = line.dist x o) (hq : q.length = line.dist y o) :
    z ∈ p.support ∨ z ∈ q.support := by
  obtain ⟨w, hw, he⟩ := connected.thin_triangles isTree.hasGromovProductBound hz hp hq
  have hzw : line.dist z w = 0 := by simpa using he
  rwa [connected.dist_eq_zero_iff.mp hzw]

example :
    let := (connected_top (V := Fin 3)).vertexMetric
    HasGromovProductBound (Fin 3) 0 ∧
      ∀ p ∈ (⊤ : SimpleGraph (Fin 3)).vertexInterval 1 2,
        Dist.dist (0 : Fin 3) p = gromovProduct 0 1 (2 : Fin 3) + 1 / 2 := by
  refine ⟨completeGraph_hasGromovProductBound, fun p hp ↦ ?_⟩
  exact (completeGraph_dist_side (o := 0) (by decide) (by decide) (by decide) hp).2

example {V : Type*} {D : SimpleGraph V} (t : D.IsTree) (x y o : V)
    {w : D.Walk x y} (hw : w.length = D.dist x y) :
    let := t.connected.vertexMetric
    ∃ p ∈ w.support, Dist.dist o p ≤ gromovProduct o x y + 1 / 2 := by
  obtain ⟨p, hp, _, he⟩ := t.connected.exists_dist_side_le t.hasGromovProductBound o hw
  exact ⟨p, hp, by simpa using he⟩

example (C : ℕ) :
    ¬(mulCayley (Set.range (IntLattice.cube 2).val)).HasThinTriangles C :=
  IntLattice.cube_not_thin le_rfl C

example : (line □ (⊤ : SimpleGraph Bool)).HasThinTriangles 4 := by
  have h := (connected.boxProd (connected_top (V := Bool))).hasThinTriangles_of_bound
    isTree.complete_factor_bound
  norm_num at h
  exact h

example {V : Type*} {D : SimpleGraph V} (t : D.IsTree) {x y z : V}
    (w : D.Walk x y) (hz : z ∈ D.vertexInterval x y) : z ∈ w.support := by
  have h : D.HasThinTriangles 0 := by
    simpa using t.connected.hasThinTriangles_of_bound t.hasGromovProductBound
  obtain ⟨v, hv, hd⟩ := t.connected.near_walk h w w.length.lt_two_pow_self.le hz
  have he : z = v := t.connected.dist_eq_zero_iff.mp (by simpa using hd)
  rwa [he]

example {x y z : ℤ × Bool} {w : (line □ (⊤ : SimpleGraph Bool)).Walk x y}
    (hz : z ∈ (line □ (⊤ : SimpleGraph Bool)).vertexInterval x y)
    (ha : ∀ v ∈ w.support, 12 < (line □ (⊤ : SimpleGraph Bool)).dist z v) :
    8 < w.length := by
  have h := (connected.boxProd (connected_top (V := Bool))).hasThinTriangles_of_bound
    isTree.complete_factor_bound
  norm_num at h
  exact (connected.boxProd connected_top).pow_lt_length_of_avoids (k := 3) h hz ha
