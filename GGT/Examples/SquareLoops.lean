/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.LineAutomorphisms
public import GGT.Metric.LocalGeodesic
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Locally geodesic squares

**Source.** Touikan,
[Figure 3.8.5](https://ntouikan.ext.unb.ca/MATH6022/IntroCGGT/html_output/section-20.html)
illustrates the failure of local-to-global control in the axial grid. We give
one parametrisation for all side lengths.
-/

@[expose] public section

open SimpleGraph PeriodicLine

namespace AxialGrid

/-- Horizontal and vertical unit moves in the integer plane. -/
def graph : SimpleGraph (ℤ × ℤ) := line □ line

theorem dist_eq (x y : ℤ × ℤ) :
    graph.dist x y = (y.1 - x.1).natAbs + (y.2 - x.2).natAbs := by
  have hd (a b : ℤ) : line.dist a b = (b - a).natAbs := geodesic.dist a b
  unfold graph SimpleGraph.dist
  rw [edist_boxProd, ← (connected x.1 y.1).coe_dist_eq_edist,
    ← (connected x.2 y.2).coe_dist_eq_edist, hd, hd, ← Nat.cast_add, ENat.toNat_natCast]

/-- Walk round the square of side s, starting east at the origin. -/
def square (s t : ℕ) : ℤ × ℤ :=
  if t ≤ s then (t, 0)
  else if t ≤ 2 * s then (s, (t : ℤ) - s)
  else if t ≤ 3 * s then (3 * (s : ℤ) - t, s)
  else (0, 4 * (s : ℤ) - t)

theorem square_closed (s : ℕ) : square s (4 * s) = square s 0 := by
  unfold square
  split_ifs <;> ext <;> dsimp <;> omega

theorem square_local {k s : ℕ} (hk : k ≤ s) :
    graph.IsLocalGeodesic k (4 * s) (square s) := by
  intro i j hij hj h
  rw [dist_eq]
  unfold square
  split_ifs <;> dsimp <;> omega

/-- Even prescribing the local window and a lower bound on the length
leaves room for a locally geodesic closed walk. -/
theorem exists_closed (k m : ℕ) :
    ∃ n > m, ∃ f : ℕ → ℤ × ℤ, graph.IsLocalGeodesic k n f ∧ f n = f 0 :=
  ⟨4 * (k + m + 1), by omega, square (k + m + 1), square_local (by omega), square_closed _⟩

end AxialGrid
