/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.DiamondHeight
public import GGT.Crystallography.HoneycombDual
public import GGT.Metric.Graph
public import GGT.Metric.QuasiIsometry

/-!
# Translation orbits in the honeycomb dual

**Sources.** Eppstein, [§2, Figure 1](https://arxiv.org/pdf/0807.2218#page=2),
and Nica, [Example 4.12](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=12),
give the two models. We classify the cell translation orbits in grid
coordinates and test coarse density as in Löh,
[Proposition 4.1.10](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=97)
with the graph vertex metrics.
-/

@[expose] public section

open SimpleGraph IntegerGrid

namespace Honeycomb

abbrev Grid := Fin 3 → ℤ

def slide (d : ℤ × ℤ) (x : Grid) : Grid := x + ![-d.1, -d.2, d.1 + d.2]

theorem slide_coords (d : ℤ × ℤ) (p : Site) :
    slide d (coords p) = coords (translate d p) := (coords_translate d p).symm

theorem slide_zero (x : Grid) : slide 0 x = x := by
  funext i
  fin_cases i <;> simp [slide]

theorem slide_add (a b : ℤ × ℤ) (x : Grid) : slide (a + b) x = slide a (slide b x) := by
  funext i
  fin_cases i <;> simp [slide] <;> omega

theorem slide_dist (d : ℤ × ℤ) (x y : Grid) :
    (graph _).dist (slide d x) (slide d y) = (graph _).dist x y := by
  rw [(steps _).dist, (steps _).dist]
  simp [taxi, slide]

theorem same_orbit (x y : Grid) : (∃ d, slide d x = y) ↔ height x = height y := by
  constructor
  · rintro ⟨d, rfl⟩
    simp [height, Fin.sum_univ_three, slide]
    omega
  · intro he
    simp only [height, Fin.sum_univ_three] at he
    refine ⟨(x 0 - y 0, x 1 - y 1), ?_⟩
    funext i
    fin_cases i <;> simp [slide]
    omega

theorem height_onto : Function.Surjective (height : Grid → ℤ) := by
  intro h
  exact ⟨![h, 0, 0], by simp [height, Fin.sum_univ_three]⟩

/-- Fix x and move y along its entire cell translation orbit. -/
theorem orbit_distance (x y : Grid) :
    IsLeast (Set.range fun d ↦ (graph _).dist x (slide d y))
      (height x - height y).natAbs := by
  let z : Grid := ![x 0 + (height y - height x), x 1, x 2]
  have he : height y = height z := by
    simp [z, height, Fin.sum_univ_three]
    omega
  obtain ⟨d, hd⟩ := (same_orbit y z).mpr he
  constructor
  · refine ⟨d, ?_⟩
    change (graph _).dist x (slide d y) = _
    rw [hd, (steps _).dist]
    simp [taxi, z, Fin.sum_univ_three]
  · rintro _ ⟨a, rfl⟩
    have ha := (same_orbit y (slide a y)).mp ⟨a, rfl⟩
    exact ha.symm ▸ height_bound x (slide a y)

theorem range_coords : Set.range coords = layers (Fin 3) := by
  ext x
  exact ⟨by rintro ⟨p, rfl⟩; exact coords_mem p, fun hx ↦ onto_layers ⟨x, hx⟩⟩

theorem nearest_distance (x : Grid) :
    IsLeast (Set.range fun p ↦ (graph _).dist x (coords p)) (depth x) := by
  obtain ⟨p, hp⟩ := onto_layers ⟨_, correct_mem x 0⟩
  refine ⟨⟨p, ?_⟩, ?_⟩
  · change (graph _).dist x (coords p) = _
    rw [hp]
    exact dist_correct x 0
  · rintro _ ⟨q, rfl⟩
    exact depth_le x (coords_mem q)

theorem coords_dist (p q : Site) :
    (graph _).dist (coords p) (coords q) = net.graph.dist p q :=
  ((steps _).dist _ _).trans (dist p q).symm

theorem exists_depth (n : ℕ) : ∃ x : Grid, depth x = n := by
  obtain ⟨x, hx⟩ := height_onto (-(n : ℤ))
  refine ⟨x, ?_⟩
  simp [depth, adjustment, hx]

theorem not_quasiIsometry :
    let := axisSteps.connected.vertexMetric
    let := (steps (Fin 3)).connected.vertexMetric
    ¬ Metric.QuasiIsometry coords := by
  intro _ _
  rintro ⟨_, R, _, hr⟩
  obtain ⟨n, hn⟩ := exists_nat_gt R
  obtain ⟨x, hx⟩ := exists_depth n
  obtain ⟨p, hp⟩ := hr x
  change ((graph _).dist (coords p) x : ℝ) ≤ R at hp
  rw [dist_comm] at hp
  have hle := depth_le x (coords_mem p)
  rw [hx] at hle
  exact hn.not_ge (le_trans (by exact_mod_cast hle) hp)

end Honeycomb
