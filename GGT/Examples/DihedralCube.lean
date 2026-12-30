/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.RootedMedian
public import GGT.Metric.Semicube
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Two generating sets in the dihedral group of order eight

**Source.** Dixon, [Example 1(iii), p. 387](https://doi.org/10.1017/S0004972700034055),
and [Example 2, p. 391](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/5005F1930F6877DE28A58FD9B4A262CC/S0004972700034055a.pdf/groups_with_a_cayley_graph_isomorphic_to_a_hypercube.pdf#page=7).
We test the two displayed choices separately. The first gives an odd
closed walk. The second gives the three-cube.
-/

@[expose] public section

open SimpleGraph DihedralGroup
open scoped symmDiff

namespace DihedralCube

abbrev D := DihedralGroup 4

def a : D := r 2
def b : D := sr 0
def c : D := sr 1

theorem relations :
    a * a = 1 ∧ b * b = 1 ∧ c * c = 1 ∧ a * b = b * a ∧ a * c = c * a ∧
      b * c = c * b * a ∧ b * c ≠ c * b := by decide +kernel

/-- With the printed relation, b c b c a returns to the identity. -/
theorem odd_relation {G : Type*} [Group G] {x y z : G}
    (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1) (he : y * z = z * y * x) :
    y * z * y * z * x = 1 := by
  calc
    _ = y * z * (y * z) * x := by simp only [mul_assoc]
    _ = y * z * (z * y * x) * x := by conv => lhs; arg 1; arg 2; rw [he]
    _ = 1 := by rw [← mul_assoc, ← mul_assoc, mul_assoc y z z, hz, mul_one,
      hy, one_mul, hx]

def printed : SimpleGraph D := mulCayley {a, b, c}

def printedNext (x : D) : Finset D := {x * a, x * b, x * c}

/-- The obstruction uses just these three nonidentity steps and the displayed relations. -/
theorem not_median_of_relation {G : Type*} [Group G] {S : Set G} {x y z : G}
    (sx : x ∈ S) (sy : y ∈ S) (sz : z ∈ S) (nx : x ≠ 1) (ny : y ≠ 1) (nz : z ≠ 1)
    (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1) (he : y * z = z * y * x) :
    ¬ (mulCayley S).IsMedianGraph := by
  intro g
  have edge (u : G) {v : G} (sv : v ∈ S) (nv : v ≠ 1) : (mulCayley S).Adj u (u * v) :=
    (mulCayley_adj' _ _ _).mpr ⟨by simpa using nv, v, sv, Or.inl rfl⟩
  have h₁ := g.edge_dist 1 (edge 1 sy ny)
  rw [one_mul] at h₁
  have h₂ := g.edge_dist 1 (edge y sz nz)
  have h₃ := g.edge_dist 1 (edge (y * z) sy ny)
  have h₄ := g.edge_dist 1 (edge (y * z * y) sz nz)
  have h₅ := g.edge_dist 1 (edge (y * z * y * z) sx nx)
  rw [odd_relation hx hy hz he] at h₅
  omega

theorem printed_not_median : ¬ printed.IsMedianGraph := by
  obtain ⟨hx, hy, hz, _, _, he, _⟩ := relations
  exact not_median_of_relation (S := {a, b, c}) (by simp) (by simp) (by simp)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hx hy hz he

def reflections : Set D := {a * b, b, c}

theorem involutions : ∀ x ∈ reflections, x ≠ 1 ∧ x * x = 1 := by
  unfold reflections
  decide +kernel

def code : D → Finset (Fin 3)
  | r i => match i.val with
    | 0 => ∅
    | 1 => {0, 1}
    | 2 => {0, 2}
    | _ => {1, 2}
  | sr i => match i.val with
    | 0 => {0}
    | 1 => {1}
    | 2 => {2}
    | _ => {0, 1, 2}

def next (x : D) : Finset D := {x * (a * b), x * b, x * c}

theorem certified : (mulCayley reflections).Connected ∧
    (mulCayley reflections).IsWallMap (fun x ↦ (code x : Set (Fin 3))) := by
  apply walls_of_layers code next
  · unfold reflections
    decide +kernel
  · decide +kernel

theorem all_corners : ∀ s : Finset (Fin 3), ∃ x, code x = s := by decide +kernel

theorem median : (mulCayley reflections).IsMedianGraph :=
  (interTest_cayley code certified.2 certified.1 (by decide +kernel)).mp (by decide +kernel)

end DihedralCube
