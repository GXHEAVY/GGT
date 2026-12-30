/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Metric.MedianTest
import GGT.Examples.DihedralCube
import GGT.Examples.RootedLimits
meta import GGT.Metric.MedianTest
meta import GGT.Examples.DihedralCube
meta import GGT.Examples.RootedLimits

/-!
# Recovering coordinates in small graphs

**Sources.** [Dixon, Examples 1 and 2](https://doi.org/10.1017/S0004972700034055)
and [Imrich, Klavžar and Mulder, Theorem 2.2](https://faculty.washington.edu/moishe/branko/MR/Maximal%20simplicial%20arrangements/Simplicial%20Arrangements/Imrich.Klavzar.pdf#page=3).
-/

open SimpleGraph SimpleGraph.MedianTest DihedralCube
open scoped symmDiff

set_option linter.hashCommand false

example : cayleyTest DihedralCube.next = true ↔ (mulCayley reflections).IsMedianGraph := by
  apply cayleyTest_iff
  unfold reflections
  decide +kernel

example : medianTest PuncturedCube.next 0 = true ↔ PuncturedCube.graph.IsMedianGraph := by
  apply medianTest_iff
  change ∀ x y, y ∈ PuncturedCube.next x ↔
      (PuncturedCube.code x ∆ PuncturedCube.code y).card = 1
  decide +kernel

example : exactTest DihedralHexagon.next 1 = true := by
  apply exact_of_wallMap _ DihedralHexagon.certified.1 DihedralHexagon.certified.2
  unfold DihedralHexagon.generators
  decide +kernel

#guard (cuts DihedralCube.next).card == 6
#guard ((cuts DihedralCube.next).filter fun s ↦ 1 ∉ s).card == 3
#guard cayleyTest DihedralCube.next
#guard medianTest DihedralCube.next 1
#guard exactTest DihedralHexagon.next 1
#guard !cayleyTest DihedralHexagon.next
#guard exactTest PuncturedCube.next 0
#guard interTest (select (cuts PuncturedCube.next) 0)
#guard !medianTest PuncturedCube.next 0

example : ∀ x y, y ∈ printedNext x ↔ printed.Adj x y := by
  unfold printed
  decide +kernel

#guard !exactTest printedNext 1
#guard !cayleyTest printedNext

-- Even a table of empty rows would pass the intersection test.
#guard !medianTest (fun _ : Fin 2 ↦ ∅) 0
#guard medianTest (fun _ : Fin 1 ↦ ∅) 0
