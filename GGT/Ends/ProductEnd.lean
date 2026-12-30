/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.WallBall
public import Mathlib.Topology.MetricSpace.GromovProduct
import Mathlib.Tactic.Linarith

/-!
# Gromov sequences and components outside balls

**Source.** Buckley and Falk, [pp. 3–4](https://archive.maths.nuim.ie/staff/sbuckley/Papers/CAT0_natural.pdf#page=3),
define the joint product condition and the natural map to ends. We use integer
distances and the components outside closed balls in a connected graph.
-/

@[expose] public section

open Filter

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {o : V} {r s : ℕ → V}
    {a b : D.BallEnd o}

/-- Mixed Gromov products tend jointly to infinity. -/
def SharesProducts (D : SimpleGraph V) (o : V) (r s : ℕ → V) : Prop :=
  ∀ k : ℕ, ∃ N, ∀ i ≥ N, ∀ j ≥ N, 2 * k + D.dist (r i) (s j) <
    D.dist o (r i) + D.dist o (s j)

abbrev IsGromovSequence (D : SimpleGraph V) (o : V) (r : ℕ → V) : Prop :=
  D.SharesProducts o r r

theorem Connected.sharesProducts_iff (c : D.Connected) :
    letI := c.vertexMetric
    D.SharesProducts o r s ↔ ∀ A : ℝ, ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      A < Metric.gromovProduct o (r i) (s j) := by
  let := c.vertexMetric
  have test (k i j : ℕ) :
      2 * k + D.dist (r i) (s j) < D.dist o (r i) + D.dist o (s j) ↔
        (k : ℝ) < Metric.gromovProduct o (r i) (s j) := by
    rw [Metric.gromovProduct_eq]
    change _ ↔ (k : ℝ) < ((D.dist o (r i) : ℝ) + D.dist o (s j) - D.dist (r i) (s j)) / 2
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), lt_sub_iff_add_lt, mul_comm]
    exact_mod_cast Iff.rfl
  constructor
  · intro h A
    obtain ⟨k, hk⟩ := exists_nat_gt A
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun i hi j hj ↦ hk.trans ((test _ _ _).mp (hN i hi j hj))⟩
  · intro h k
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun i hi j hj ↦ (test _ _ _).mpr (hN i hi j hj)⟩

/-- High product excludes the ball from every shortest path. -/
theorem Connected.mem_of_product (c : D.Connected) {k : ℕ}
    {C : D.ComponentCompl {v | D.dist v o ≤ k}} {x y : V} (hy : y ∈ C)
    (h : 2 * k + D.dist x y < D.dist o x + D.dist o y) : x ∈ C := by
  by_contra hx
  obtain ⟨p, hp⟩ := c.exists_walk_length_eq_dist x y
  obtain ⟨z, hz, he⟩ := p.meets_cut hx hy
  have ht := c.mem_vertexInterval.mp (c.mem_vertexInterval_of_shortest hp hz)
  change D.dist z o ≤ k at he
  rw [dist_comm] at he
  rw [dist_comm (u := x)] at ht
  have h₁ := c.dist_triangle (u := o) (v := z) (w := x)
  have h₂ := c.dist_triangle (u := o) (v := z) (w := y)
  omega

/-- Each Gromov sequence determines a unique ball direction. -/
theorem IsGromovSequence.exists_ballEnd (h : D.IsGromovSequence o r) (c : D.Connected) :
    ∃! a : D.BallEnd o, ∀ m, ∀ᶠ n in atTop, r n ∈ (a.part m).supp := by
  have hex (m : ℕ) : ∃ C : D.ComponentCompl {v | D.dist v o ≤ m},
      ∀ᶠ n in atTop, r n ∈ C.supp := by
    obtain ⟨N, hN⟩ := h m
    have he := hN N le_rfl N le_rfl
    rw [dist_self, dist_comm] at he
    have hn : r N ∉ {v | D.dist v o ≤ m} := by
      change ¬ D.dist (r N) o ≤ m
      omega
    refine ⟨D.componentComplMk hn, ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn'
    exact c.mem_of_product (D.componentComplMk_mem hn) (hN n hn' N le_rfl)
  choose C hC using hex
  have nested {m n : ℕ} (hmn : m ≤ n) : (C n).supp ⊆ (C m).supp := by
    have hs : {v | D.dist v o ≤ m} ⊆ {v | D.dist v o ≤ n} := fun _ hv ↦ le_trans hv hmn
    obtain ⟨j, hj, hk⟩ := ((hC n).and (hC m)).exists
    exact (ComponentCompl.hom_eq_iff_le _ hs _).mp
      ((ComponentCompl.hom_eq_iff_not_disjoint _ hs _).mpr
        (Set.not_disjoint_iff.mpr ⟨_, hj, hk⟩))
  refine ⟨⟨C, nested⟩, hC, fun b hb ↦ ?_⟩
  apply BallEnd.ext
  funext m
  obtain ⟨j, hj, hk⟩ := ((hb m).and (hC m)).exists
  exact hj.choose_spec.symm.trans hk.choose_spec

theorem SharesProducts.ballEnd_eq (h : D.SharesProducts o r s) (c : D.Connected)
    (ha : ∀ m, ∀ᶠ n in atTop, r n ∈ (a.part m).supp)
    (hb : ∀ m, ∀ᶠ n in atTop, s n ∈ (b.part m).supp) : a = b := by
  apply BallEnd.ext
  funext m
  obtain ⟨N, hN⟩ := h m
  obtain ⟨j, hj, hx, hy⟩ := ((eventually_ge_atTop N).and ((ha m).and (hb m))).exists
  have hz : r j ∈ (b.part m).supp := c.mem_of_product hy (hN j hj j hj)
  exact hx.choose_spec.symm.trans hz.choose_spec

end SimpleGraph
