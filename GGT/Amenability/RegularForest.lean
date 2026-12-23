/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.QuasiIsometry
public import GGT.Metric.RegularForest

/-!
# Regular forests in bounded neighbourhoods of Schreier graphs

**Source.** F. M. Schneider,
[Proposition 2.1 and Theorem 2.2](https://arxiv.org/pdf/1702.07955#page=4).
The action is represented by a connected simple Schreier graph of a finite
generating family. Forest edges can join vertices more than one step apart.
-/

public section

namespace Group.Generators

open MulAction SimpleGraph

variable {G ι : Type*} [Group G] [Finite ι] (P : Generators G ι)

theorem not_amenable_iff_schreier_forest {V X : Type*} [MulAction G X] {D : SimpleGraph V}
    (e : P.simpleSchreier X ≃g D) (c : D.Connected) {d : ℕ} (hd : 3 ≤ d) :
    ¬ HasInvariantProbability G X ↔ ∃ (r : ℕ) (T : SimpleGraph V) (_ : T.LocallyFinite),
      T.IsAcyclic ∧ T.IsRegularOfDegree d ∧ ∀ x y, T.Adj x y → D.dist x y ≤ r := by
  let := P.locallyFinite_of_schreierIso e c
  let := c.vertexMetric
  have hx := c.uniformlyLocallyFinite (fun r ↦ ⟨_, fun x ↦ (P.schreier_ball_bound e c x r).2⟩)
  have he := Metric.hasDoublingCondition_iff_regular_forest hx hd
  have hw (x y : V) (r : ℕ) : Dist.dist x y ≤ r ↔ D.dist x y ≤ r := Nat.cast_le
  rw [P.not_amenable_iff_doubling e c]
  simpa only [hw] using c.doubling_iff.symm.trans he

/-- Prescribing any degree at least three gives the same criterion. -/
theorem not_amenable_iff_regular_forest {d : ℕ} (hd : 3 ≤ d) :
    ¬ HasInvariantProbability G G ↔ ∃ (r : ℕ) (T : SimpleGraph G) (_ : T.LocallyFinite),
      T.IsAcyclic ∧ T.IsRegularOfDegree d ∧ ∀ x y, T.Adj x y → P.wordLength (x⁻¹ * y) ≤ r := by
  let := P.normedGroup
  have he := Metric.hasDoublingCondition_iff_regular_forest P.uniformlyLocallyFinite hd
  have hw (x y : G) (r : ℕ) : Dist.dist x y ≤ r ↔ P.wordLength (x⁻¹ * y) ≤ r := Nat.cast_le
  simpa only [hw] using P.not_amenable_iff_metric_doubling.trans he

end Group.Generators
