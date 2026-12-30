/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Ends.LimitSet
import GGT.Examples.Ladder
import GGT.Examples.LineAutomorphisms
import GGT.Metric.MedianProduct

/-!
# Every point on the third rail has two nearest points on the other rails

**Source.** Compare Gouëzel,
[§10, pp. 65–66](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=65).
We let the choice of nearest point vary at every index.
-/

open SimpleGraph PeriodicLine Set

set_option linter.privateModule false

namespace RailTest

abbrev D := line □ (⊤ : SimpleGraph (Fin 3))

theorem c : D.Connected := connected.boxProd connected_top

def rails : Set (ℤ × Fin 3) := {x | x.2 ≠ 2}

theorem formula (x y : ℤ × Fin 3) :
    D.dist x y = line.dist x.1 y.1 + if x.2 = y.2 then 0 else 1 := by
  rw [connected.dist_boxProd connected_top, dist_top]

theorem near (x : ℤ × Fin 3) : D.dist x (x.1, 0) ≤ 1 := by
  rw [formula, dist_self]
  split <;> decide

theorem quasiconvex : D.IsQuasiconvex 1 rails := by
  intro x _ y _
  obtain ⟨w, hw⟩ := c.exists_walk_length_eq_dist x y
  exact ⟨w, hw, fun z _ ↦ ⟨(z.1, 0), show (0 : Fin 3) ≠ 2 by decide, near z⟩⟩

theorem nearest (x : ℤ) (a : Fin 3) (ha : a ≠ 2) :
    D.IsNearMinimizer 0 rails (x, 2) (x, a) := by
  refine ⟨ha, fun y hy ↦ ?_⟩
  change y.2 ≠ 2 at hy
  simp [formula, Ne.symm ha, Ne.symm hy]

example (x : ℤ) : ¬ ∃ a, D.IsGate rails (x, 2) a := by
  rintro ⟨a, ha⟩
  have e (i : Fin 3) (hi : i ≠ 2) : a = (x, i) :=
    ha.eq_of_nearest c (nearest x i hi).1 ((nearest x i hi).2 a ha.1)
  have h := (e 0 (by decide)).symm.trans (e 1 (by decide))
  simp at h

theorem lineDist (i j : ℤ) : line.dist i j = (j - i).natAbs := geodesic.dist i j

def run : D.GromovSeq (0, 2) := by
  refine ⟨fun i ↦ (i, 2), fun k ↦ ⟨k + 1, fun i hi j hj ↦ ?_⟩⟩
  simp only [formula, lineDist, ite_true]
  omega

example (a : ℕ → Fin 3) (ha : ∀ i, a i ≠ 2) :
    D.IsGromovSequence (0, 2) (fun i ↦ (i, a i)) ∧
      D.SharesProducts (0, 2) run.val (fun i ↦ (i, a i)) := by
  have ht := c.hasThinTriangles_of_bound (isTree.complete_factor_bound (W := Fin 3))
  let v := fun i : ℕ ↦ ((i : ℤ), a i)
  have hv : ∀ i, D.IsNearMinimizer 0 rails (run.val i) (v i) :=
    fun i ↦ nearest _ _ (ha i)
  have hr : (GromovBoundary.mk run).Represented rails := by
    apply (quasiconvex.represented_iff_unbounded c ht hv).mpr
    intro k
    refine ⟨k + 1, ?_⟩
    simp only [formula, v, lineDist]
    split <;> omega
  exact ⟨(quasiconvex.projected_iff c ht hv).mpr hr, quasiconvex.shares_of_represented c ht hv hr⟩

example {C : ℕ} (ht : D.HasThinTriangles C) :
    (GromovBoundary.map c c ht (f := id)
      (by let := c.vertexMetric; exact (Metric.QuasiIsometry.id _).1)
      (0, 2) (GromovBoundary.mk run)).Represented (id '' rails) ↔
      (GromovBoundary.mk run).Represented rails :=
  GromovBoundary.represented_image_iff c c ht _ _ _

example {C : ℕ} (ht : D.HasThinTriangles C) :
    (∀ k : ℕ, ∃ i : ℕ, k < D.dist (0, 2) ((i : ℤ) + 1, 0)) ↔
      (GromovBoundary.mk run).Represented rails := by
  have he : let := c.vertexMetric; Metric.QuasiIsometricEmbedding (id : ℤ × Fin 3 → _) := by
    let := c.vertexMetric
    exact (Metric.QuasiIsometry.id _).1
  apply GromovBoundary.projected_image_iff c c ht he quasiconvex (0, 2) run
    (A := 1) (v := fun i ↦ ((i : ℤ) + 1, 0))
  intro i
  rw [image_id]
  refine ⟨show (0 : Fin 3) ≠ 2 by decide, fun y hy ↦ ?_⟩
  change y.2 ≠ 2 at hy
  change D.dist (i, 2) ((i : ℤ) + 1, 0) ≤ D.dist (i, 2) y + 1
  simp [formula, Ne.symm hy, lineDist]

end RailTest
