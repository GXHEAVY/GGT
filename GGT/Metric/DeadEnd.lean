/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Geometry.Group.WordMetric

/-!
# Dead ends in a word metric

**Sources.** Cleary and Taback,
[Definitions 4.1–4.2](https://arxiv.org/pdf/math/0309344#page=9)
and Riley, [*The Geometry of Solvable Groups*, p. 36](https://pi.math.cornell.edu/~riley/Teaching/Solvable_groups/The_Geometry_of_Solvable_Groups-Amin_Saied.pdf#page=39).
Depth here counts the first step outside the closed ball, including the
escaping step. A dead end thus has depth at least two if an exit exists.
-/

@[expose] public section

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι)

/-- No single step from x increases distance from the identity. -/
def IsDeadEnd (x : G) : Prop :=
  ∀ g, P.wordLength g ≤ 1 → P.wordLength (x * g) ≤ P.wordLength x

/-- The shortest path from x to the exterior of its closed word ball has length k. -/
def HasEscapeDepth (x : G) (k : ℕ) : Prop :=
  (∀ g, P.wordLength g < k → P.wordLength (x * g) ≤ P.wordLength x) ∧
    ∃ g, P.wordLength g = k ∧ P.wordLength x < P.wordLength (x * g)

variable {P} {x : G} {k l : ℕ}

theorem HasEscapeDepth.isDeadEnd (h : P.HasEscapeDepth x k) (hk : 1 < k) : P.IsDeadEnd x :=
  fun g hg ↦ h.1 g (hg.trans_lt hk)

theorem HasEscapeDepth.unique (hk : P.HasEscapeDepth x k) (hl : P.HasEscapeDepth x l) :
    k = l := by
  obtain ⟨g, hg, he⟩ := hk.2
  obtain ⟨u, hu, hv⟩ := hl.2
  exact le_antisymm (le_of_not_gt fun h ↦ hv.not_ge (hk.1 u (hu.trans_lt h)))
    (le_of_not_gt fun h ↦ he.not_ge (hl.1 g (hg.trans_lt h)))

end Group.Generators
