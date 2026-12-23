/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.QuasiIsometryDoubling
public import GGT.Amenability.Geometric

/-!
# Quasi-isometry invariance of amenability

**Source.** Ceccherini-Silberstein, Grigorchuk and de la Harpe,
[Proposition 38 and footnote 4](https://arxiv.org/pdf/1603.04212#page=22).
Transfer metric doubling to the graph and word metrics. Uniform ball
bounds for finitely generated groups hold by left translation.
-/

public section

namespace SimpleGraph.Connected

open Metric Set

variable {V W : Type*} {D : SimpleGraph V} {E : SimpleGraph W} (c : D.Connected) (d : E.Connected)

theorem doubling_iff :
    let := c.vertexMetric
    HasDoublingCondition V ↔ ∃ r, D.DoublesAt r := by
  let := c.vertexMetric
  have h (x y : V) (r : ℕ) : Dist.dist x y ≤ (r : ℝ) ↔ D.dist x y ≤ r :=
    Nat.cast_le
  simp only [HasDoublingCondition, DoublesAt, h]

theorem uniformlyLocallyFinite [D.LocallyFinite]
    (h : ∀ r : ℕ, ∃ M, ∀ x, {y | D.dist y x ≤ r}.ncard ≤ M) :
    let := c.vertexMetric
    UniformlyLocallyFinite V := by
  let := c.vertexMetric
  dsimp only
  intro r
  obtain ⟨M, hm⟩ := h r
  refine ⟨M, fun x ↦ ?_⟩
  rw [c.vertex_closedBall]
  exact ⟨c.finite_closedBall x r, hm x⟩

/-- On graphs with uniform bounds for each ball radius, quasi-isometries
preserve positivity of vertex expansion. -/
theorem vertexExpansion_iff_of_quasiIsometry [D.LocallyFinite] [E.LocallyFinite]
    (hv : ∀ r : ℕ, ∃ M, ∀ x, {y | D.dist y x ≤ r}.ncard ≤ M)
    (hw : ∀ r : ℕ, ∃ M, ∀ x, {y | E.dist y x ≤ r}.ncard ≤ M)
    {f : V → W} (hf : let := c.vertexMetric; let := d.vertexMetric; Metric.QuasiIsometry f) :
    D.HasVertexExpansion ↔ E.HasVertexExpansion := by
  let := c.vertexMetric
  let := d.vertexMetric
  have he := Metric.QuasiIsometry.doubling_iff (f := f) hf (c.uniformlyLocallyFinite hv)
    (d.uniformlyLocallyFinite hw)
  rw [c.hasVertexExpansion_iff hv, d.hasVertexExpansion_iff hw]
  exact c.doubling_iff.symm.trans (he.trans d.doubling_iff)

end SimpleGraph.Connected

namespace Group.Generators

open Metric MulAction

variable {G H ι κ : Type*} [Group G] [Group H] (P : Generators G ι) [Finite ι]

theorem uniformlyLocallyFinite :
    let := P.normedGroup
    UniformlyLocallyFinite G := by
  let := P.normedGroup
  exact fun r ↦ ⟨P.wordGrowth r, fun x ↦
    ⟨P.finite_word_closedBall x r, (P.ncard_word_closedBall x r).le⟩⟩

theorem not_amenable_iff_metric_doubling :
    let := P.normedGroup
    ¬ HasInvariantProbability G G ↔ HasDoublingCondition G := by
  have he := P.mulCayley_connected.doubling_iff
  rw [P.mulCayley_vertexMetric] at he
  exact P.not_amenable_iff_cayley_doubling.trans he.symm

/-- No homomorphism, continuity or basepoint condition on the map is needed. -/
theorem IsQuasiIsometry.amenable_iff {P : Generators G ι} {Q : Generators H κ}
    [Finite κ] {f : G → H} (hf : P.IsQuasiIsometry Q f) :
    HasInvariantProbability G G ↔ HasInvariantProbability H H := by
  let := P.normedGroup
  let := Q.normedGroup
  apply not_iff_not.mp
  have he := Metric.QuasiIsometry.doubling_iff (f := f) hf P.uniformlyLocallyFinite
    Q.uniformlyLocallyFinite
  exact P.not_amenable_iff_metric_doubling.trans (he.trans Q.not_amenable_iff_metric_doubling.symm)

end Group.Generators
