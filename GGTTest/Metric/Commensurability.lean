/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Commensurability
public import GGT.Metric.GroupInvariant

/-!
# Testing commensurability by geometric properties

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definition 4.4.6 and Corollary 4.4.7](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=117).
We combine the comparison with the geometric property of amenability.
-/

open Group MulAction

universe u

variable {G H : Type u} [Group G] [Group H]

example (A : Subgroup G) [A.FiniteIndex] [FG A] : FG G ∧ QuasiIsometric G A := by
  have : FG G := (fg_finiteIndex_iff A).mp inferInstance
  exact ⟨this, .of_finiteIndex A⟩

example (N : Subgroup G) [N.Normal] [Finite N] [FG (G ⧸ N)] :
    FG G ∧ QuasiIsometric G (G ⧸ N) := by
  have : FG G := (fg_quotient_finite_iff N).mp inferInstance
  exact ⟨this, .of_finite_quotient N⟩

example [FG G] (h : Group.Commensurable G H) : FG H ∧ QuasiIsometric G H :=
  h.weaklyCommensurable.fg_and_quasiIsometric

example [FG G] (hg : HasInvariantProbability G G) (hh : ¬ HasInvariantProbability H H) :
    ¬ WeaklyCommensurable G H := by
  intro h
  obtain ⟨_, hq⟩ := h.fg_and_quasiIsometric
  exact hh (geometricProperty_amenable G H hq hg)
