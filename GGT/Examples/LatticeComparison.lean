/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.WallpaperP4
public import GGT.Growth.LatticeMetric

/-!
# Distinguishing the plane from three-dimensional space

**Source.** Clara Löh, *Geometric Group Theory*,
[Example 5.2.8](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=141).
Our examples include the translation lattice in the wallpaper group p4.
-/

public section

open IntLattice

variable {ι κ : Type*} [Finite ι] [Finite κ]

theorem IntLattice.plane_not_quasiIsometric_space
    (P : Group.Generators (Lattice 2) ι) (Q : Group.Generators (Lattice 3) κ) :
    ¬ ∃ f, P.IsQuasiIsometry Q f := by
  rw [exists_quasiIsometry_iff]
  decide

namespace WallpaperP4

/-- The actual translation map, with arbitrary finite generating families. -/
theorem translation_quasiIsometry (P : Group.Generators Plane ι)
    (Q : Group.Generators G κ) : P.IsQuasiIsometry Q translation :=
  P.isQuasiIsometry_of_finiteIndex Q translation SemidirectProduct.inl_injective

/-- A third independent direction cannot fit into p4 with bounded distortion. -/
theorem no_space_embedding (P : Group.Generators (Lattice 3) ι)
    (Q : Group.Generators G κ) : ¬ ∃ f, P.IsQuasiIsometricEmbedding Q f := by
  rintro ⟨f, hf⟩
  have h : 3 ≤ 2 := (P.growthLE_of_quasiIsometricEmbedding Q hf).degree_le
    Q.wordGrowth_mono Q.wordGrowth_pos (polynomialGrowth P) (quadratic_growth Q)
  omega

end WallpaperP4
