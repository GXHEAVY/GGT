/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Detecting a bridge by vertex labels

**Source.** Mathlib v4.37.1, `SimpleGraph.isBridge_iff` in
`Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected`.
Along a walk avoiding the distinguished edge a label that changes only there is constant.
-/

public section

namespace SimpleGraph

/-- If a function on the vertices changes value only across a given edge, that
edge separates its endpoints. -/
theorem isBridge_of_labelling {V X : Type*} {D : SimpleGraph V} {x y : V}
    (c : V → X) (h : c x ≠ c y)
    (hc : ∀ u v, D.Adj u v → c u ≠ c v → s(u, v) = s(x, y)) : D.IsBridge s(x, y) := by
  rw [isBridge_iff]
  rintro ⟨p⟩
  have he {a b : V} (q : (D.deleteEdges {s(x, y)}).Walk a b) : c a = c b := by
    induction q with
    | nil => rfl
    | cons ha _ ih =>
      obtain ⟨h₁, h₂⟩ := deleteEdges_adj.mp ha
      exact Eq.trans (by_contra fun hn ↦ h₂ (hc _ _ h₁ hn)) ih
  exact h (he p)

end SimpleGraph
