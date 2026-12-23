/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.PeriodicLine
public import GGT.Tree.Descent
public import GGT.Tree.Axis

/-!
# Automorphisms of the integer line

**Source.** Figà-Talamanca and Nebbia,
[Theorem 3.2](https://assets.cambridge.org/97805214/24448/excerpt/9780521424448_excerpt.pdf#page=7).
The two reflections distinguish a fixed vertex from a fixed edge.
-/

@[expose] public section

namespace PeriodicLine

open SimpleGraph

theorem isTree : line.IsTree := by
  refine ⟨connected, line.isAcyclic_of_unique_descent Int.natAbs ?_⟩
  intro x y z hy hz h k
  rw [line_adj] at hy hz
  omega

theorem geodesic : line.IsGeodesicLine id :=
  isTree.isGeodesicLine (fun i ↦ (line_adj _ _).mpr (by simp [add_comm]))
    (fun i ↦ by simp)

/-- Reflection about the point with coordinate `a/2`. -/
def reflect (a : ℤ) : line ≃g line where
  toFun x := a - x
  invFun x := a - x
  left_inv x := by dsimp; omega
  right_inv x := by dsimp; omega
  map_rel_iff' := by
    intro x y
    change line.Adj (a - x) (a - y) ↔ line.Adj x y
    rw [line_adj, line_adj]
    omega

def shift (a : ℤ) : line ≃g line where
  toFun x := x + a
  invFun x := x - a
  left_inv x := by dsimp; omega
  right_inv x := by dsimp; omega
  map_rel_iff' := by
    intro x y
    change line.Adj (x + a) (y + a) ↔ line.Adj x y
    rw [line_adj, line_adj]
    omega

theorem reflect_even (a : ℤ) : reflect (2 * a) a = a := show 2 * a - a = a by omega

theorem reflect_odd (a : ℤ) : InvertsEdge (reflect (2 * a + 1)) := by
  refine ⟨a, (line_adj _ _).mpr (Or.inl ?_), ?_⟩
  · change 1 + a = 2 * a + 1 - a
    omega
  · change 2 * a + 1 - (2 * a + 1 - a) = a
    omega

theorem translates_shift {n : ℕ} (hn : 0 < n) : TranslatesLine (shift n) id n :=
  ⟨geodesic, hn, fun _ ↦ rfl⟩

end PeriodicLine
