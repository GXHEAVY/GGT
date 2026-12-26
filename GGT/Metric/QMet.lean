/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.FiniteDistance
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.InducedCategory

/-!
# Metric spaces and quasi-isometries

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Remark 4.1.12 and Definition 4.1.13](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=99)
give the quotient category and its automorphism groups.
[Definition 4.6.9](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=131)
uses functors from this category or a subcategory as invariants.
-/

@[expose] public section

open CategoryTheory Metric

universe u v w

/-- Objects of the category with quasi-isometric embeddings modulo finite distance. -/
structure QMet where
  /-- The underlying space. -/
  carrier : Type u
  /-- Its metric. -/
  [metric : MetricSpace carrier]

namespace QMet

instance : CoeSort QMet (Type u) := ⟨carrier⟩
attribute [instance] metric

/-- Regard a metric space as an object of the quotient category. -/
def of (X : Type u) [MetricSpace X] : QMet := ⟨X⟩

/-- Representatives of morphisms. -/
abbrev Rep (X Y : QMet) := { f : X → Y // QuasiIsometricEmbedding f }

/-- Two embeddings represent the same arrow exactly at finite distance. -/
def distanceSetoid (X Y : QMet) : Setoid (Rep X Y) where
  r f g := FiniteDistance f.val g.val
  iseqv := ⟨fun f ↦ .refl f.val, fun h ↦ h.symm, fun h k ↦ h.trans k⟩

variable {X Y Z : QMet.{u}}

/-- Composition on representatives, in diagrammatic order. -/
def Rep.comp (f : Rep X Y) (g : Rep Y Z) : Rep X Z :=
  ⟨g.val ∘ f.val, g.property.comp f.property⟩

instance : LargeCategory QMet where
  Hom X Y := Quotient (distanceSetoid X Y)
  id X := Quotient.mk _ ⟨id, (QuasiIsometry.id X).1⟩
  comp := Quotient.map₂ Rep.comp (by
    intro f f' h g g' k
    exact FiniteDistance.trans (FiniteDistance.postcomp h g.property)
      (FiniteDistance.precomp k f'.val))
  id_comp := by rintro X Y ⟨f⟩; rfl
  comp_id := by rintro X Y ⟨f⟩; rfl
  assoc := by rintro W X Y Z ⟨f⟩ ⟨g⟩ ⟨h⟩; rfl

/-- The arrow of a given quasi-isometric embedding. -/
def hom {f : X → Y} (hf : QuasiIsometricEmbedding f) : X ⟶ Y :=
  Quotient.mk (distanceSetoid X Y) ⟨f, hf⟩

theorem hom_eq_iff {f g : X → Y} (hf : QuasiIsometricEmbedding f)
    (hg : QuasiIsometricEmbedding g) :
    hom (X := X) (Y := Y) hf = hom hg ↔ FiniteDistance f g :=
  Quotient.eq

theorem hom_comp {f : X → Y} {g : Y → Z} (hf : QuasiIsometricEmbedding f)
    (hg : QuasiIsometricEmbedding g) :
    hom (X := X) (Y := Y) hf ≫ hom (Y := Z) hg = hom (hg.comp hf) := rfl

/-- The two composites of a quasi-inverse pair represent identities. -/
def isoOfInverse {f : X → Y} {g : Y → X} (hf : QuasiIsometricEmbedding f)
    (hg : QuasiIsometricEmbedding g) (h : QuasiInverse f g) : X ≅ Y where
  hom := hom hf
  inv := hom hg
  hom_inv_id := by
    obtain ⟨r, hr⟩ := h
    exact Quotient.sound (show FiniteDistance (g ∘ f) id from
      ⟨max r 0, le_max_right _ _, fun x ↦ (hr x (f x)).1.trans (le_max_left _ _)⟩)
  inv_hom_id := by
    obtain ⟨r, hr⟩ := h
    exact Quotient.sound (show FiniteDistance (f ∘ g) id from
      ⟨max r 0, le_max_right _ _, fun y ↦ (hr (g y) y).2.trans (le_max_left _ _)⟩)

/-- A representative is a quasi-isometry exactly when its class is invertible. -/
theorem isIso_hom_iff {f : X → Y} (hf : QuasiIsometricEmbedding f) :
    IsIso (hom (X := X) (Y := Y) hf) ↔ QuasiIsometry f := by
  constructor
  · rintro ⟨⟨⟨g⟩, _, h⟩⟩
    have hd : FiniteDistance (f ∘ g.val) id :=
      (hom_eq_iff (X := Y) (Y := Y) (hf.comp g.property) (QuasiIsometry.id Y).1).mp h
    obtain ⟨r, hr, hu⟩ := hd
    exact ⟨hf, r, hr, fun y ↦ ⟨g.val y, hu y⟩⟩
  · intro h
    obtain ⟨g, hg, hi⟩ := h.exists_quasiInverse
    exact (isoOfInverse (X := X) (Y := Y) hf hg.1 hi).isIso_hom

/-- Choose an isomorphism representing a quasi-isometry. -/
noncomputable def iso {f : X → Y} (hf : QuasiIsometry f) : X ≅ Y :=
  haveI := (isIso_hom_iff (X := X) (Y := Y) hf.1).mpr hf
  asIso (hom hf.1)

/-- A functorial quasi-isometry invariant on all metric spaces. Restricted domains
use the same functor type with the chosen subcategory in place of QMet. -/
abbrev Invariant (C : Type v) [Category.{w} C] := QMet.{u} ⥤ C

/-- Functorial invariants defined only on a specified full subcategory. -/
abbrev InvariantOn (P : QMet.{u} → Prop) (C : Type v) [Category.{w} C] :=
  InducedCategory QMet (Subtype.val : Subtype P → QMet) ⥤ C

end QMet

/-- The quasi-isometry group, with multiplication in function composition order. -/
abbrev Metric.QuasiIsometryGroup (X : Type u) [MetricSpace X] :=
  Aut (QMet.of X)
