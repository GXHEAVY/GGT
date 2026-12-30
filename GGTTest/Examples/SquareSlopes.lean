/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.Examples.SquareSlopes
import GGT.Examples.SquareSlopes

/-!
# Tests for four slopes and failed pair conditions

**Source.** Tidmore, [p. 1432](https://ems.press/content/serial-article-files/29893#page=4).
Check a square example, a repeated direction and a missing level.
-/

open SimpleGraph IntegerSlopes WallpaperP4

example : WallDual.RealizesPairs axisWalls (coords forms) :=
  pairs forms four_pairs

example : ¬ (forms 2 ![0, 0] = 0 ∧ forms 3 ![0, 0] = 1) :=
  missing_values _

set_option linter.hashCommand false in
#guard taxi (coords forms ![0, 0]) (coords forms ![1, 0]) == 3

set_option linter.hashCommand false in
#guard taxi (coords forms ![7, 0]) (coords forms ![0, 7]) == 28

example : ¬ WallDual.RealizesPairs axisWalls
    (coords (fun _ : Fin 2 ↦ AddMonoidHom.id ℤ)) := by
  intro h
  obtain ⟨x, h0, h1⟩ := (of_pairs _ h).separate 0 1 (by decide)
  change x = 0 at h0
  exact (ne_of_gt (show 0 < x from h1)) h0

example : ¬ WallDual.RealizesPairs axisWalls
    (coords (fun _ : Fin 1 ↦ (AddMonoidHom.id ℤ + AddMonoidHom.id ℤ))) := by
  intro h
  obtain ⟨x, hx⟩ := (of_pairs _ h).onto 0 1
  change x + x = 1 at hx
  omega
