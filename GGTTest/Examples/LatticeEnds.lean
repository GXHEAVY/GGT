/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Examples.LatticeEnds
import GGT.Examples.WallpaperP4

/-!
# The grid, the lattice and the wallpaper group p4

**Source.** Druţu and Kapovich,
[Exercise 9.4 and Lemma 9.5](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=308).
We test the graph, different choices of generators and a finite extension.
-/

open SimpleGraph

example : Nat.card (PeriodicLine.line □ PeriodicLine.line).end = 1 :=
  PeriodicLine.connected.card_ends_boxProd PeriodicLine.connected

example (x y : IntLattice.Lattice 1) :
    ((IntLattice.cube 1).prod (IntLattice.cube 1)).wordLength (x, y) =
      (IntLattice.cube 1).wordLength x + (IntLattice.cube 1).wordLength y :=
  Group.Generators.wordLength_prod _ _ _

example : Nat.card (mulCayley (Set.range (IntLattice.cube 2).val)).end = 1 :=
  IntLattice.card_ends_of_two_le _ le_rfl

example {ι : Type*} [Finite ι] (P : Group.Generators WallpaperP4.G ι) :
    Nat.card (mulCayley (Set.range P.val)).end = 1 :=
  IntLattice.card_ends_of_finiteIndex P WallpaperP4.translation SemidirectProduct.inl_injective
