/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.SchreierMetric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Topology.MetricSpace.Basic

/-!
# The vertex metric of a connected graph

**Source.** Clara Löh, *Geometric Group Theory*,
[Def. 4.2.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=100).
We use the integer distance on vertices and its real-valued metric. Closed balls
in this metric correspond to open graph balls with the radius increased by one.
-/

@[expose] public section

namespace SimpleGraph.Connected

open Set

variable {V : Type*} {D : SimpleGraph V} (c : D.Connected)

/-- The vertex distance as a real-valued metric, installed only where needed. -/
@[instance_reducible]
noncomputable def vertexMetric : MetricSpace V where
  dist x y := (D.dist x y : ℝ)
  dist_self x := by simp
  dist_comm x y := by rw [SimpleGraph.dist_comm]
  dist_triangle x y z := by
    exact_mod_cast (c.dist_triangle (u := x) (v := y) (w := z))
  eq_of_dist_eq_zero h := c.dist_eq_zero_iff.mp (by exact_mod_cast h)

include c

theorem dist_le_succ_iff (y x : V) (r : ℕ) :
    D.dist y x ≤ r + 1 ↔ D.dist y x ≤ r ∨
      ∃ z, D.dist z x ≤ r ∧ D.Adj z y := by
  have he (v : V) (k : ℕ) : D.dist v x ≤ k ↔ D.edist v x ≤ k := by
    rw [← Nat.cast_le (α := ℕ∞), SimpleGraph.dist,
      ENat.natCast_toNat (edist_ne_top_iff_reachable.mpr (c v x))]
  simp only [he, edist_le_succ_iff]

theorem finite_closedBall [D.LocallyFinite] (x : V) (r : ℕ) :
    {y | D.dist y x ≤ r}.Finite := by
  induction r with
  | zero => simp [c.dist_eq_zero_iff]
  | succ r ih =>
    refine (ih.union (ih.biUnion (t := D.neighborSet) fun z _ ↦ Set.toFinite _)).subset ?_
    intro y hy
    rcases (c.dist_le_succ_iff y x r).mp hy with h | ⟨z, hz, ha⟩
    · exact Or.inl h
    · exact Or.inr (mem_biUnion hz ha)

theorem vertex_closedBall (x : V) (r : ℕ) :
    let := c.vertexMetric
    Metric.closedBall x r = {y | D.dist y x ≤ r} := by
  let := c.vertexMetric
  ext y
  rw [Metric.mem_closedBall]
  exact Nat.cast_le

theorem vertex_closedBall_eq_ball (x : V) (r : ℕ) :
    let := c.vertexMetric
    Metric.closedBall x r = D.ball x (r + 1) := by
  dsimp only
  rw [c.vertex_closedBall]
  ext y
  rw [mem_ofPred, mem_ball, ENat.lt_add_one_iff (ENat.natCast_ne_top r),
    ← Nat.cast_le (α := ℕ∞), SimpleGraph.dist,
    ENat.natCast_toNat (edist_ne_top_iff_reachable.mpr (c y x))]

end SimpleGraph.Connected

open SimpleGraph Set in
/-- The Cayley vertex metric and the word metric are the same metric structure. -/
theorem Group.Generators.mulCayley_vertexMetric {G ι : Type*} [Group G]
    (P : Group.Generators G ι) :
    P.mulCayley_connected.vertexMetric = P.normedGroup.toMetricSpace := by
  apply MetricSpace.ext
  apply congrArg (@Dist.mk G)
  funext x y
  change ((mulCayley (range P.val)).dist x y : ℝ) = (P.wordLength (x⁻¹ * y) : ℝ)
  rw [P.mulCayley_dist]
