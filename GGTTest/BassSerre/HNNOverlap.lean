/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module


import GGT.BassSerre.HNNOverlap
import GGT.Ends.Prod
import GGT.Growth.Integers

/-!
# Two choices of edge group in a plane

**Source.** Compare [Yang, Theorem 4.10](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf#page=5).
We test the trivial and full edge groups and rule out matching the two families of planes.
-/

open BassSerre.HNN

set_option linter.privateModule false

namespace HNNOverlapChecks

abbrev Z := Multiplicative ℤ
abbrev Plane := Z × Z
abbrev small := MulEquiv.refl (⊥ : Subgroup Plane)
abbrev large := MulEquiv.refl (⊤ : Subgroup Plane)

theorem plane : Group.OneEnded Plane := by
  let P := Int.unitStep.prod Int.unitStep
  exact P.oneEnded_iff.mpr P.card_ends_prod

theorem small_finite : ¬Infinite (⊥ : Subgroup Plane) := by
  intro h
  exact _root_.not_finite ↥(⊥ : Subgroup Plane)

theorem large_infinite : Infinite (⊤ : Subgroup Plane) :=
  Infinite.of_injective _ (Subgroup.topEquiv (G := Plane)).symm.injective

example : ¬(base small).IsQNormal := mt (isQNormal_base_iff small).mp small_finite
example : (base large).IsQNormal := (isQNormal_base_iff large).mpr large_infinite

example : ¬Group.OneEnded (HNNExtension Plane ⊥ ⊥ small) :=
  mt (oneEnded_iff_of_base small plane).mp small_finite

example : Group.OneEnded (HNNExtension Plane ⊤ ⊤ large) :=
  (oneEnded_iff_of_base large plane).mpr large_infinite

example {ι κ : Type*} [Finite ι] [Finite κ]
    (P : Group.Generators (HNNExtension Plane ⊥ ⊥ small) ι)
    (Q : Group.Generators (HNNExtension Plane ⊤ ⊤ large) κ)
    {f : HNNExtension Plane ⊥ ⊥ small → HNNExtension Plane ⊤ ⊤ large}
    (hf : let := P.mulCayley_connected.vertexMetric
          let := Q.mulCayley_connected.vertexMetric
          Metric.QuasiIsometricEmbedding f)
    (hl : ∀ x, ∃ y, Q.MatchesCosets f (base small) (base large) x y)
    (hr : ∀ y, ∃ x, Q.MatchesCosets f (base small) (base large) x y) : False :=
  small_finite ((infinite_iff_of_base_matches small large P Q hf hl hr).mpr large_infinite)

example {ι κ : Type*} [Finite ι] [Finite κ]
    {A B C D : Subgroup Plane} (φ : A ≃* B) (ψ : C ≃* D)
    (P : Group.Generators (HNNExtension Plane A B φ) ι)
    (Q : Group.Generators (HNNExtension Plane C D ψ) κ)
    {f : HNNExtension Plane A B φ → HNNExtension Plane C D ψ}
    (hf : let := P.mulCayley_connected.vertexMetric
          let := Q.mulCayley_connected.vertexMetric
          Metric.QuasiIsometricEmbedding f)
    (hl : ∀ x, ∃ y, Q.MatchesCosets f (base φ) (base ψ) x y)
    (hr : ∀ y, ∃ x, Q.MatchesCosets f (base φ) (base ψ) x y) :
    Group.OneEnded (HNNExtension Plane A B φ) ↔
      Group.OneEnded (HNNExtension Plane C D ψ) :=
  oneEnded_iff_of_base_matches φ ψ P Q hf hl hr plane

end HNNOverlapChecks
