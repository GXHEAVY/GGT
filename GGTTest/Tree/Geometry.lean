/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.FreeGroup.Hyperbolicity
import GGT.Examples.LatticeHyperbolicity

/-!
# Gromov product checks with the specified word metrics

**Source.** Löh, *Geometric Group Theory*,
[§6.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=174).
-/

open Metric FreeGroup IntLattice

example (o x y z : FreeGroup (Fin 2)) :
    let := (standardGenerators (Fin 2)).normedGroup
    min (gromovProduct o x y) (gromovProduct o y z) ≤ gromovProduct o x z :=
  standard_min_gromovProduct_le o x y z

-- Select the word metric explicitly because the underlying coordinate type has a metric.
example :
    let : PseudoMetricSpace (Lattice 2) := (cube 2).normedGroup.toPseudoMetricSpace
    ¬ ∃ δ : ℝ, ∀ o x y z : Lattice 2,
      min (gromovProduct o x y) (gromovProduct o y z) - δ ≤ gromovProduct o x z := by
  dsimp only
  rintro ⟨δ, h⟩
  obtain ⟨o, x, y, z, he⟩ := cube_not_hyperbolic (d := 2) le_rfl δ
  exact he.not_ge (h o x y z)
