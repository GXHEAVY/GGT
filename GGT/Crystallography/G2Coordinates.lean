/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Crystallography.RootGraphs
public import Mathlib.LinearAlgebra.RootSystem.Finite.G2

/-!
# The G₂ steps in root coordinates

**Source.** Mathlib's
[coefficient list](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/LinearAlgebra/RootSystem/Finite/G2.lean#L307-L316)
is ordered by opposite pairs in the simple root basis. We convert to the
basis consisting of the short simple root and the sum of the two simple roots.
-/

@[expose] public section

namespace RootGraph

/-- If the simple roots are α and β, then aα + bβ = (a−b)α + b(α+β). -/
def fromSimple (v : Fin 2 → ℤ) : Plane := point (v 0 - v 1) (v 1)

/-- The listed positive and negative steps agree with the full coefficient list. -/
theorem g2_coefficients :
    RootPairing.EmbeddedG2.allCoeffs.map fromSimple =
      (List.finRange 6).flatMap (fun i ↦ [g2.val i, (g2.val i)⁻¹]) := by
  decide

end RootGraph
