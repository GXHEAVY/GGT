/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.WordSphereFinset
public import GGT.GroupAction.SchreierMetric

/-!
# Root steps on one lattice

**Source.** Baake and Grimm,
[Figure 1 and Table 1](https://arxiv.org/pdf/cond-mat/9706122#page=4)
compare the A₂ and G₂ graphs. Our basis consists of two short roots at 120 degrees.
The multiplicative type tag lets us apply the word metric to translation vectors.
-/

@[expose] public section

namespace RootGraph

open Multiplicative SimpleGraph

/-- The translation lattice in a short-root basis. -/
abbrev Plane := Multiplicative (ℤ × ℤ)

def point (x y : ℤ) : Plane := ofAdd (x, y)

theorem closure_eq_top_of_basis {ι : Type*} (v : ι → Plane)
    (hx : point 1 0 ∈ Set.range v) (hy : point 0 1 ∈ Set.range v) :
    Subgroup.closure (Set.range v) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  obtain ⟨⟨x, y⟩, rfl⟩ := ofAdd.surjective g
  let S := Subgroup.closure (Set.range v)
  have he : point 1 0 ^ x * point 0 1 ^ y = point x y := by
    simp [point, ← ofAdd_zsmul, ← ofAdd_add, Prod.smul_mk]
  rw [show ofAdd (x, y) = _ from he.symm]
  exact S.mul_mem (S.zpow_mem (Subgroup.subset_closure hx) x)
    (S.zpow_mem (Subgroup.subset_closure hy) y)

/-- Three directions and their inverses give all six roots of A₂. -/
def a2 : Group.Generators Plane (Fin 3) where
  val := ![point 1 0, point 0 1, point 1 1]
  closure_eq_top := closure_eq_top_of_basis _ ⟨0, rfl⟩ ⟨1, rfl⟩

/-- The three extra directions and their inverses are the long roots of G₂. -/
def g2 : Group.Generators Plane (Fin 6) where
  val := ![point (-1) 1, point 1 0, point 0 1, point 1 1, point 2 1, point 1 2]
  closure_eq_top := closure_eq_top_of_basis _ ⟨1, rfl⟩ ⟨2, rfl⟩

/-- Vertex distance counts the fewest root steps in the displacement. -/
theorem dist_eq {ι : Type*} (P : Group.Generators Plane ι) (x y : ℤ × ℤ) :
    (mulCayley (Set.range P.val)).dist (ofAdd x) (ofAdd y) = P.wordLength (ofAdd (y - x)) := by
  rw [P.mulCayley_dist, sub_eq_neg_add]
  rfl

theorem neighbors {ι : Type*} [Fintype ι] (P : Group.Generators Plane ι) (x : Plane) :
    ((mulCayley (Set.range P.val)).neighborSet x).ncard = (P.wordSphereFinset 1).card := by
  rw [P.mulCayley_neighborSet, Set.ncard_image_of_injective _ (mul_right_injective x),
    P.card_wordSphereFinset]
  rfl

theorem a2_neighbors (x : Plane) :
    ((mulCayley (Set.range a2.val)).neighborSet x).ncard = 6 := by
  rw [neighbors]
  decide

theorem g2_neighbors (x : Plane) :
    ((mulCayley (Set.range g2.val)).neighborSet x).ncard = 12 := by
  rw [neighbors]
  decide

end RootGraph
