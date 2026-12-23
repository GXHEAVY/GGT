/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.HyperbolicLattices
public import GGT.FreeGroup.Hyperbolicity

/-!
# Hyperbolicity beyond a preferred generating set

**Source.** Löh,
[§6.3](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=174).
-/

open Group SimpleGraph IntLattice

example {ι : Type*} [Finite ι] (P : Generators (FreeGroup (Fin 2)) ι) :
    ∃ C, (mulCayley (Set.range P.val)).HasThinTriangles C :=
  P.wordHyperbolic_iff_thin.mp (FreeGroup.wordHyperbolic _)

example {ι : Type*} [Finite ι] (P : Generators (Lattice 2) ι)
    (f : Lattice 2 → FreeGroup (Fin 2)) :
    ¬P.IsQuasiIsometricEmbedding (FreeGroup.standardGenerators _) f :=
  no_embedding_of_wordHyperbolic le_rfl P _ (FreeGroup.wordHyperbolic _) f

example : WordHyperbolic (Lattice 1) := (wordHyperbolic_iff 1).mpr le_rfl

example : ¬WordHyperbolic WallpaperP4.G := WallpaperP4.not_wordHyperbolic

example {G : Type*} [CommGroup G] [FG G] : WordHyperbolic G ↔ IsVirtuallyCyclic G :=
  Group.wordHyperbolic_iff_of_abelian_subgroup (⊤ : Subgroup G)
