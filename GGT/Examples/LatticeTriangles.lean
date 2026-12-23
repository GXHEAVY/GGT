/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.LatticeHyperbolicity
public import GGT.Metric.Rips

/-!
# No uniform triangle bound for simultaneous steps in higher rank

**Sources.** Löh,
[Example 6.3.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=174)
and Gouëzel,
[thin-triangles-implies-hyperbolic](https://isa-afp.org/browser_info/current/AFP/Gromov_Hyperbolicity/outline.pdf#page=62).
-/

public section

open SimpleGraph

/-- In rank at least two the Cayley graph for simultaneous unit steps has
triangles of unbounded thickness. -/
theorem IntLattice.cube_not_thin {d : ℕ} (hd : 2 ≤ d) (C : ℕ) :
    ¬(mulCayley (Set.range (cube d).val)).HasThinTriangles C := by
  intro hc
  obtain ⟨δ, h⟩ := (cube d).exists_bound_iff_thin.mpr ⟨C, hc⟩
  obtain ⟨o, x, y, z, hlt⟩ := cube_not_hyperbolic hd δ
  exact hlt.not_ge (h o x y z)
