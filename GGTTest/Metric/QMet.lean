/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.QMet

/-!
# Checks for the quasi-isometry category

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Proposition 4.1.11 and Definition 4.1.13](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=98)
and [Definition 4.6.9](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=131).
-/

open CategoryTheory Metric

universe u

variable {X Y Z : Type u} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

example {f g : X → Y} (hf : QuasiIsometry f) (h : FiniteDistance f g) :
    QuasiIsometry g := hf.of_finiteDistance h

example {f : X → Y} {g : Y → Z} (hf : Bilipschitz f) (hg : Bilipschitz g) :
    Bilipschitz (g ∘ f) := hg.comp hf

example {e : X ≃ Y} {u : Y ≃ Z} (he : Bilipschitz e) (hu : Bilipschitz u) :
    Bilipschitz (e.trans u) := he.trans hu

-- The quasi-isometry group of a bounded space is trivial (Example 4.1.14).
example (r : ℝ) (hr : 0 ≤ r) (h : ∀ x y : X, dist x y ≤ r) :
    Subsingleton (QuasiIsometryGroup X) := by
  have hall : Subsingleton (QMet.of X ⟶ QMet.of X) := by
    constructor
    rintro ⟨f⟩ ⟨g⟩
    exact Quotient.sound (show FiniteDistance f.val g.val from ⟨r, hr, fun x ↦ h _ _⟩)
  exact ⟨fun a b ↦ Aut.ext (Iso.ext (hall.elim a.asIso.hom b.asIso.hom))⟩

noncomputable example {f : X → Y} (hf : QuasiIsometry f) :
    QuasiIsometryGroup X ≃* QuasiIsometryGroup Y :=
  Aut.autMulEquivOfIso (QMet.iso (X := QMet.of X) (Y := QMet.of Y) hf)

noncomputable example {C : Type*} [Category C] (F : QMet.Invariant.{u} C)
    {f : X → Y} (hf : QuasiIsometry f) : F.obj (QMet.of X) ≅ F.obj (QMet.of Y) :=
  F.mapIso (QMet.iso hf)

example {C : Type*} [Category C] (F : QMet.Invariant.{u} C) (P : QMet.{u} → Prop) :
    QMet.InvariantOn P C :=
  inducedFunctor (Subtype.val : Subtype P → QMet) ⋙ F
