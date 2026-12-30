/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.QuasiAction
public import GGT.Metric.QMet
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# The homomorphism of a quasi-action

**Source.** Druţu and Kapovich, *Geometric Group Theory*,
[Exercise 8.61, p. 274](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=294).
We use the category of metric spaces with arrows modulo finite distance.
-/

@[expose] public section

open CategoryTheory

namespace Metric.QuasiAction

variable {G X : Type*} [Group G] [MetricSpace X] {p : G → X → X}

/-- The class of each map gives an automorphism. The product acts right factor first. -/
noncomputable def toQI (hp : QuasiAction p) : G →* QuasiIsometryGroup X where
  toFun g := Aut.of (QMet.iso (X := QMet.of X) (Y := QMet.of X) (hp.quasiIsometry g))
  map_one' := by
    obtain ⟨r, hr, h⟩ := hp.one
    apply Aut.ext
    apply Iso.ext
    exact (QMet.hom_eq_iff (X := QMet.of X) (Y := QMet.of X)
      (hp.quasiIsometry 1).1 (QuasiIsometry.id X).1).mpr ⟨r, hr, h⟩
  map_mul' g h := by
    obtain ⟨s, hs, k⟩ := hp.mul
    apply Aut.ext
    apply Iso.ext
    exact (QMet.hom_eq_iff (X := QMet.of X) (Y := QMet.of X)
      (hp.quasiIsometry (g * h)).1
      ((hp.quasiIsometry g).1.comp (hp.quasiIsometry h).1)).mpr ⟨s, hs, k g h⟩

/-- A separate displacement bound is allowed for each element of the kernel. -/
theorem mem_ker_toQI (hp : QuasiAction p) (g : G) :
    g ∈ hp.toQI.ker ↔ FiniteDistance (p g) id := by
  rw [MonoidHom.mem_ker]
  refine Iff.trans ?_ (QMet.hom_eq_iff (X := QMet.of X) (Y := QMet.of X)
    (hp.quasiIsometry g).1 (QuasiIsometry.id X).1)
  exact ⟨fun h ↦ congrArg (fun a : QuasiIsometryGroup X ↦ a.asIso.hom) h,
    fun h ↦ Aut.ext (Iso.ext h)⟩

end Metric.QuasiAction
