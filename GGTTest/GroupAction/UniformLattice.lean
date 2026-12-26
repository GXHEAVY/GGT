/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.UniformLattice

/-!
# Comparing uniform lattices

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 4.5.9](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=126).
The group itself need not be finitely generated or Hausdorff.
-/

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {S T : Subgroup G}

example (hs : S.UniformLattice) (ht : T.UniformLattice) :
    Group.HasSetCoupling.{u, u, u} S T :=
  (hs.coupling ht).toSet

example [Group.FG S] [Group.FG T] (hs : S.UniformLattice) (ht : T.UniformLattice) :
    Group.QuasiIsometric S T :=
  hs.quasiIsometric ht
