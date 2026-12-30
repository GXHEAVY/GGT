/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.CliqueChain
public import GGT.Metric.QuasiIsometry
public import GGT.Metric.Graph
public import Mathlib.Topology.Instances.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# A quasi-isometric embedding along the interval chain

**Source.** Krön and Möller,
[Definition 3.8, p. 1002](https://www.sciencedirect.com/science/article/pii/S0095895607001396/pdf#page=9),
test a simple ray by comparing intrinsic and ambient distances. Here we allow
bounded jumps and use a quasi-isometric embedding of the natural numbers.
-/

@[expose] public section

open SimpleGraph
open scoped symmDiff

namespace CliqueChain

theorem radius (n : ℕ) : graph.dist (level n) root = n + 2 := by
  simp [distance_root, level]
  omega

theorem jump (n : ℕ) : graph.dist (level n) (level (n + 1)) ≤ 3 := by
  rw [Simplex.distance]
  have hs : (level n).val ∆ (level (n + 1)).val ⊆ {n, 2 * n + 2, 2 * n + 3} := by
    intro i hi
    simp [Finset.mem_symmDiff, level] at *
    omega
  apply (Finset.card_le_card hs).trans
  exact (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))

theorem bounds {m n : ℕ} (h : m ≤ n) :
    n - m ≤ graph.dist (level m) (level n) ∧ graph.dist (level m) (level n) ≤ 3 * (n - m) := by
  have c : graph.Connected := Simplex.connected base
  constructor
  · have ht := c.dist_triangle (u := level n) (v := level m) (w := root)
    rw [radius, radius, SimpleGraph.dist_comm] at ht
    omega
  · induction h with
    | refl => simp
    | @step n h ih =>
      have ht := c.dist_triangle (u := level m) (v := level n) (w := level (n + 1))
      refine ht.trans ((Nat.add_le_add ih (jump n)).trans ?_)
      change m ≤ n at h
      omega

theorem embedding :
    letI := (Simplex.connected base).vertexMetric
    Metric.QuasiIsometricEmbedding level := by
  let _ := (Simplex.connected base).vertexMetric
  refine ⟨3, 0, by norm_num, le_rfl, fun m n ↦ ?_⟩
  wlog h : m ≤ n generalizing m n
  · rw [_root_.dist_comm m n, _root_.dist_comm (level m) (level n)]
    exact this n m (by omega)
  rw [Nat.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)), neg_sub]
  obtain ⟨ha, hb⟩ := bounds h
  have hl : (n : ℝ) - m ≤ graph.dist (level m) (level n) := by
    rw [← Nat.cast_sub h]
    exact_mod_cast ha
  have hu : (graph.dist (level m) (level n) : ℝ) ≤ 3 * (n - (m : ℝ)) := by
    rw [← Nat.cast_sub h]
    exact_mod_cast hb
  change (graph.dist (level m) (level n) : ℝ) ≤ _ ∧
    _ ≤ 3 * (graph.dist (level m) (level n) : ℝ) + 0
  constructor <;> linarith

theorem reaches {n m : ℕ} (h : n ≤ m) : level m ∈ (direction.part n).supp :=
  direction.nested h (graph.componentComplMk_mem (level_far m))

end CliqueChain
