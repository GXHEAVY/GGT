/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.WallParity
public import GGT.Coxeter.WordLength
public import GGT.GroupAction.SchreierMetric
public import GGT.Metric.Walls

/-!
# Coxeter distance counts separating reflections

**Source.** Dyer,
[equations (4.1.1)–(4.1.2)](https://arxiv.org/pdf/1108.5557#page=15)
gives the cocycle for left inversions. We derive the wall count on the
right Cayley graph. Compare Cashen's
[wall distance, Definition 1.2.14](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=102).
-/

@[expose] public section

open Set SimpleGraph
open scoped symmDiff

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

@[simp]
theorem leftInversions_one : cs.leftInversions 1 = ∅ := by
  ext t
  simp [leftInversions, IsLeftInversion]

/-- Translate the wall labels of the path starting at the identity. -/
theorem symmDiff_leftInversions (x y : W) :
    cs.leftInversions x ∆ cs.leftInversions y =
      MulAut.conj x '' cs.leftInversions (x⁻¹ * y) := by
  have e := cs.leftInversions_mul x (x⁻¹ * y)
  rw [mul_inv_cancel_left] at e
  rw [e, symmDiff_symmDiff_cancel_left]

theorem ncard_symmDiff_leftInversions (x y : W) :
    (cs.leftInversions x ∆ cs.leftInversions y).ncard = cs.length (x⁻¹ * y) := by
  rw [cs.symmDiff_leftInversions, ncard_image_of_injective _ (MulAut.conj x).injective,
    cs.ncard_leftInversions]

/-- Right steps by simple reflections change one left inversion at a time. -/
theorem dist_eq_ncard_leftInversions (x y : W) :
    (mulCayley (range cs.simple)).dist x y =
      (cs.leftInversions x ∆ cs.leftInversions y).ncard := by
  rw [cs.ncard_symmDiff_leftInversions, ← cs.generators_wordLength]
  exact cs.generators.mulCayley_dist x y

theorem isWallMap_leftInversions :
    (mulCayley (range cs.simple)).IsWallMap cs.leftInversions :=
  cs.generators.mulCayley_connected.isWallMap_iff.mpr cs.dist_eq_ncard_leftInversions

/-- Inclusion of inversion sets detects vertices lying between 1 and y. -/
theorem mem_vertexInterval_one_iff {x y : W} :
    x ∈ (mulCayley (range cs.simple)).vertexInterval 1 y ↔
      cs.leftInversions x ⊆ cs.leftInversions y :=
  cs.isWallMap_leftInversions.mem_vertexInterval_of_empty_iff
    cs.generators.mulCayley_connected cs.leftInversions_one

end CoxeterSystem
