/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.Type
public import GGT.Growth.Lattice

/-!
# The growth type of every integer lattice

**Source.** Clara Löh and M. Uschold,
[sheet 10, exercise 1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=224).
With simultaneous unit steps, the ball is the cube of side length `2r + 1`.
Rank zero gives one point at every radius and the constant monomial one.
-/

public section

open GrowthFunction IntLattice

theorem lattice_growthType (n : ℕ) :
    let := (cube n).fg
    Group.growthType (Lattice n) = (monomial n).type := by
  let := (cube n).fg
  exact (cube n).growthType_eq.trans ((cube_polynomialGrowth n).growthType (cube n).wordGrowth_mono)

example (r : ℕ) : (cube 0).wordGrowth r = 1 := by simp [cube_wordGrowth]

example (r : ℕ) : (cube 2).wordGrowth r = (2 * r + 1) ^ 2 := cube_wordGrowth _ _
