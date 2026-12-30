/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.ProductRay
public import Mathlib.Data.Fintype.Sum

/-!
# A modular graph with nonunique medians

**Source.** Chalopin et al., [p. 23](https://arxiv.org/pdf/1409.3892#page=23),
for modularity. We test the distinction on the complete bipartite graph K₂,₃.
-/

open SimpleGraph

@[expose] public section

namespace ModularTest

abbrev V := Fin 2 ⊕ Fin 3
abbrev graph := completeBipartiteGraph (Fin 2) (Fin 3)

def length (x y : V) : ℕ :=
  if x = y then 0 else if x.isLeft = y.isLeft then 2 else 1

theorem adjacent (x y : V) : graph.Adj x y ↔ x.isLeft ≠ y.isLeft := by
  cases x <;> cases y <;> simp [graph, completeBipartiteGraph_adj]

theorem bridge (x y : V) (h : x.isLeft = y.isLeft) : ∃ z, graph.Adj x z ∧ graph.Adj z y := by
  cases x with
  | inl _ =>
    refine ⟨Sum.inr 0, ?_⟩
    rw [adjacent, adjacent, ← h]
    simp
  | inr _ =>
    refine ⟨Sum.inl 0, ?_⟩
    rw [adjacent, adjacent, ← h]
    simp

theorem connected : graph.Connected where
  preconnected x y := by
    by_cases h : x.isLeft = y.isLeft
    · obtain ⟨z, hx, hy⟩ := bridge x y h
      exact hx.reachable.trans hy.reachable
    exact ((adjacent x y).mpr h).reachable
  nonempty := ⟨Sum.inl 0⟩

theorem dist (x y : V) : graph.dist x y = length x y := by
  unfold length
  split_ifs with he ha
  · simp [he]
  · obtain ⟨z, hx, hy⟩ := bridge x y ha
    have h := connected.dist_triangle (u := x) (v := z) (w := y)
    rw [dist_eq_one_iff_adj.mpr hx, dist_eq_one_iff_adj.mpr hy] at h
    have h₀ : graph.dist x y ≠ 0 := mt connected.dist_eq_zero_iff.mp he
    have h₁ : graph.dist x y ≠ 1 := fun hh ↦
      (adjacent x y).mp (dist_eq_one_iff_adj.mp hh) ha
    omega
  · exact dist_eq_one_iff_adj.mpr ((adjacent x y).mpr ha)

def between (x y z : V) : Prop := length x z + length z y = length x y

def median (x y z m : V) : Prop := between x y m ∧ between z x m ∧ between z y m

instance (x y z m : V) : Decidable (median x y z m) := by
  exact inferInstanceAs (Decidable (length x m + length m y = length x y ∧
    length z m + length m x = length z x ∧ length z m + length m y = length z y))

theorem check (x y z m : V) : graph.IsMedianVertex x y z m ↔ median x y z m := by
  simp only [IsMedianVertex, connected.mem_vertexInterval, dist, median, between]

example : (∀ x y z, ∃ m, graph.IsMedianVertex x y z m) ∧ ¬ graph.IsMedianGraph := by
  constructor
  · simp only [check]
    decide +kernel
  · intro g
    have h := g.median (.inr 0) (.inr 1) (.inr 2)
    have he : (Sum.inl 0 : V) = .inl 1 :=
      h.unique ((check _ _ _ _).mpr (by decide)) ((check _ _ _ _).mpr (by decide))
    contradiction

end ModularTest
