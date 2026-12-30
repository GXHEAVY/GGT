/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.SlowChain
public import GGT.Metric.Graph
public import GGT.Metric.QuasiIsometry
public import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic.Linarith

/-!
# Sublinear escape for bounded-step sequences escaping every ball

**Source.** Krön and Möller,
[Example 3.12, pp. 1005–1006](https://www.sciencedirect.com/science/article/pii/S0095895607001396/pdf#page=12),
use sublinear heights in a strip to exclude quasi-geodesics. In our simplex graph
we instead show sublinear progress by bounding the layer change over long blocks.
-/

@[expose] public section

open SimpleGraph
open scoped symmDiff

namespace SlowChain

theorem height_of_close {x y : Vertex} (h : graph.dist x y < x.val.card) :
    height y ≤ height x + 1 := by
  by_contra hn
  have hs : x.val ⊆ x.val ∆ y.val := by
    intro i hi
    exact Finset.mem_symmDiff.mpr (.inl ⟨hi, fun hy ↦ hn (height_step hi hy)⟩)
  rw [Simplex.distance] at h
  exact h.not_ge (Finset.card_le_card hs)

variable {r : ℕ → Vertex} {B : ℕ}

theorem block_dist (step : ∀ n, graph.dist (r n) (r (n + 1)) ≤ B) (n R : ℕ) :
    graph.dist (r n) (r (n + R)) ≤ B * R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Nat.mul_succ]
    exact (Simplex.connected base).dist_triangle.trans (Nat.add_le_add ih (step (n + R)))

/-- An increment of at most one on every sufficiently late block of length R
gives a linear upper bound with slope 1/R when R is positive. -/
theorem block_bound (f : ℕ → ℕ) {N R : ℕ} (hR : 0 < R)
    (h : ∀ n ≥ N, f (n + R) ≤ f n + 1) :
    ∃ A, ∀ n, R * f n ≤ n + A := by
  refine ⟨R * (Finset.range (N + R)).sup f, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < N + R
    · exact (Nat.mul_le_mul_left R (Finset.le_sup (f := f) (Finset.mem_range.mpr hn))).trans
        (Nat.le_add_left _ _)
    have hs := Nat.mul_le_mul_left R (h (n - R) (by omega))
    rw [Nat.sub_add_cancel (by omega : R ≤ n), Nat.mul_succ] at hs
    have := ih (n - R) (by omega)
    omega

/-- Given any positive reciprocal speed, the radial distance is eventually
bounded by a line of that slope. We include the vacuous case K = 0. -/
theorem sublinear (step : ∀ n, graph.dist (r n) (r (n + 1)) ≤ B)
    (esc : ∀ M : ℕ, ∃ N, ∀ n ≥ N, M < graph.dist (r n) root) (K : ℕ) :
    ∃ A, ∀ n, K * graph.dist (r n) root ≤ n + A := by
  let R := 3 * K + 1
  obtain ⟨N, hN⟩ := esc (B * R)
  have h (n : ℕ) (hn : N ≤ n) : height (r (n + R)) ≤ height (r n) + 1 := by
    apply height_of_close
    have hx := hN n hn
    rw [Simplex.dist_origin] at hx
    exact lt_of_le_of_lt (block_dist step n R) hx
  obtain ⟨A, hA⟩ := block_bound (fun i ↦ height (r i)) (Nat.succ_pos _) h
  refine ⟨A + 7 * K, fun n ↦ ?_⟩
  rw [Simplex.dist_origin]
  apply (Nat.mul_le_mul_left K (size_bound (r n))).trans
  have ht := hA n
  nlinarith

theorem no_embedding (r : ℕ → Vertex) :
    letI := (Simplex.connected base).vertexMetric
    ¬ Metric.QuasiIsometricEmbedding r := by
  let := (Simplex.connected base).vertexMetric
  intro hr
  obtain ⟨C, _, h⟩ := Metric.QuasiIsometricEmbedding.nat_bounds hr
  have step (n : ℕ) : graph.dist (r n) (r (n + 1)) ≤ C + C := by
    have ht := (h n (n + 1)).1
    have hd : dist n (n + 1) = 1 := by
      rw [Nat.dist_eq, Nat.cast_add, Nat.cast_one]
      simp
    rw [hd, mul_one] at ht
    change (graph.dist (r n) (r (n + 1)) : ℝ) ≤ _ at ht
    exact_mod_cast ht
  let D := C * graph.dist root (r 0) + C
  have lower (n : ℕ) : n ≤ C * graph.dist (r n) root + D := by
    have hl := (h n 0).2
    rw [Nat.dist_eq, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at hl
    change (n : ℝ) ≤ C * (graph.dist (r n) (r 0) : ℝ) + C at hl
    have hl' : n ≤ C * graph.dist (r n) (r 0) + C := by exact_mod_cast hl
    have hd : graph.dist (r n) (r 0) ≤ graph.dist (r n) root + graph.dist root (r 0) :=
      (Simplex.connected base).dist_triangle
    have hs := Nat.mul_le_mul_left C hd
    rw [Nat.mul_add] at hs
    unfold D
    omega
  have esc (M : ℕ) : ∃ N, ∀ n ≥ N, M < graph.dist (r n) root := by
    refine ⟨C * M + D + 1, fun n hn ↦ ?_⟩
    by_contra! hle
    have := Nat.mul_le_mul_left C hle
    have := lower n
    omega
  obtain ⟨A, hA⟩ := sublinear step esc (2 * C)
  let n := A + 2 * D + 1
  have hu := hA n
  rw [Nat.mul_assoc] at hu
  have := lower n
  unfold n at *
  omega

end SlowChain
