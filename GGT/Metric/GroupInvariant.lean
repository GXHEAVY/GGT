/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.WordComparison

/-!
# Quasi-isometry invariants of finitely generated groups

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definitions 4.6.1 and 4.6.6, Proposition 4.6.2](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=128).
We fix one universe of groups at a time. The values can lie in another universe.
-/

@[expose] public section

namespace Group

universe u v

/-- An assignment of values to finitely generated groups, constant under quasi-isometry. -/
def IsQuasiIsometryInvariant {V : Type v} (I : ∀ (G : Type u) [Group G] [FG G], V) : Prop :=
  ∀ (G H : Type u) [Group G] [Group H] [FG G] [FG H], QuasiIsometric G H → I G = I H

/-- Unequal values obstruct quasi-isometry. -/
theorem IsQuasiIsometryInvariant.not_quasiIsometric {V : Type v}
    {I : ∀ (G : Type u) [Group G] [FG G], V} (h : IsQuasiIsometryInvariant I)
    {G H : Type u} [Group G] [Group H] [FG G] [FG H] (hne : I G ≠ I H) :
    ¬ QuasiIsometric G H :=
  fun hq ↦ hne (h G H hq)

/-- A geometric property passes from a group to every quasi-isometric group. -/
def GeometricProperty (P : ∀ (G : Type u) [Group G] [FG G], Prop) : Prop :=
  ∀ (G H : Type u) [Group G] [Group H] [FG G] [FG H], QuasiIsometric G H → P G → P H

theorem geometricProperty_iff (P : ∀ (G : Type u) [Group G] [FG G], Prop) :
    GeometricProperty P ↔ IsQuasiIsometryInvariant P := by
  constructor
  · intro h G H _ _ _ _ hq
    exact propext ⟨h G H hq, h H G hq.symm⟩
  · intro h G H _ _ _ _ hq
    exact (h G H hq).mp

open MulAction in
/-- Amenability is geometric for finitely generated groups. -/
theorem geometricProperty_amenable :
    GeometricProperty (fun G ↦ HasInvariantProbability G G) := by
  intro G H _ _ _ _ hq
  obtain ⟨_, _, _, _, _, hf⟩ := hq
  exact hf.amenable_iff.mp

end Group
