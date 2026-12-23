/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.DeadEnd
public import GGT.Growth.WordSphere
public import GGT.Metric.WordHyperbolic
import Mathlib.Tactic.Linarith

/-!
# Uniform escape from balls in hyperbolic groups

**Source.** Bogopol'skiĭ's theorem as recalled in Lehnert,
[*Some remarks on depth of dead ends in groups*, p. 2](https://arxiv.org/pdf/math/0703636#page=2).
We count the step reaching the exterior of the closed ball. The four-point
bound gives escape in any integer number of steps greater than 2δ.
-/

@[expose] public section

namespace Group.Generators

open Metric SimpleGraph Set

variable {G ι : Type*} [Group G] (P : Generators G ι)

/-- Every point admits an exit from its own closed ball in at most R steps. -/
def HasUniformEscape (R : ℕ) : Prop :=
  ∀ x : G, ∃ g, P.wordLength g ≤ R ∧ P.wordLength x < P.wordLength (x * g)

theorem HasUniformEscape.depth_le {P : Generators G ι} {R k : ℕ} {x : G}
    (h : P.HasUniformEscape R) (hx : P.HasEscapeDepth x k) : k ≤ R := by
  obtain ⟨g, hg, he⟩ := h x
  exact le_of_not_gt fun hr ↦ he.not_ge (hx.1 g (hg.trans_lt hr))

/-- Arbitrarily long finite escape distances for the given generators. -/
def HasUnboundedDepth : Prop :=
  ∀ N, ∃ x k, P.HasEscapeDepth x k ∧ N < k

theorem HasUnboundedDepth.not_uniform {P : Generators G ι}
    (h : P.HasUnboundedDepth) (R : ℕ) : ¬P.HasUniformEscape R := by
  obtain ⟨_, _, hx, hk⟩ := h R
  exact fun hR ↦ hk.not_ge (hR.depth_le hx)

theorem HasUnboundedDepth.infinite {P : Generators G ι}
    (h : P.HasUnboundedDepth) : Infinite G := by
  refine ⟨fun hf ↦ ?_⟩
  obtain ⟨R, hR⟩ := (Set.finite_range P.wordLength).bddAbove
  obtain ⟨_, k, ⟨_, g, hg, _⟩, hk⟩ := h R
  exact hk.not_ge (hg ▸ (show P.wordLength g ≤ R from hR ⟨g, rfl⟩))

section

variable [Finite ι] [Infinite G]

theorem exists_escapeDepth (x : G) : ∃ k, P.HasEscapeDepth x k := by
  classical
  have he : ∃ k, ∃ g : G, P.wordLength g = k ∧ P.wordLength x < P.wordLength (x * g) := by
    obtain ⟨y, hy⟩ := P.exists_wordLength_eq (P.wordLength x + 1)
    exact ⟨_, x⁻¹ * y, rfl, by rw [mul_inv_cancel_left, hy]; omega⟩
  refine ⟨Nat.find he, fun g hg ↦ ?_, Nat.find_spec he⟩
  exact le_of_not_gt fun h ↦ Nat.find_min he hg ⟨g, rfl, h⟩

/-- Place x at the midpoint of a segment of length 2R. One endpoint
must be farther from the identity than x is. -/
theorem escape_of_bound {δ : ℝ}
    (h : let := P.normedGroup; HasGromovProductBound G δ)
    {R : ℕ} (hR : 2 * δ < R) (x : G) :
    ∃ g, P.wordLength g = R ∧ P.wordLength x < P.wordLength (x * g) := by
  obtain ⟨w, hw⟩ := P.exists_wordLength_eq (R + R)
  obtain ⟨a, b, ha, hb, rfl⟩ := P.split_wordLength hw
  by_contra! hn
  have ha' := hn a⁻¹ (by rw [wordLength_inv, ha])
  have hb' := hn b hb
  let D := mulCayley (range P.val)
  let c := P.mulCayley_connected
  have hd : let := c.vertexMetric; HasGromovProductBound G δ := by
    unfold c
    rw [P.mulCayley_vertexMetric]
    exact h
  let := c.vertexMetric
  have hf := hasGromovProductBound_iff_four_point.mp hd x⁻¹ a⁻¹ 1 b
  change (D.dist x⁻¹ 1 : ℝ) + D.dist a⁻¹ b ≤
    max ((D.dist x⁻¹ a⁻¹ : ℝ) + D.dist 1 b)
      ((D.dist x⁻¹ b : ℝ) + D.dist a⁻¹ 1) + 2 * δ at hf
  simp only [D, mulCayley_dist, inv_inv, inv_one, one_mul, mul_one, ha, hb, hw,
    Nat.cast_add] at hf
  rw [← sub_le_iff_le_add, le_max_iff] at hf
  have h₁ : (P.wordLength (x * a⁻¹) : ℝ) ≤ P.wordLength x := by exact_mod_cast ha'
  have h₂ : (P.wordLength (x * b) : ℝ) ≤ P.wordLength x := by exact_mod_cast hb'
  rcases hf with hf | hf <;> linarith only [hf, h₁, h₂, hR]

theorem uniformEscape_of_wordHyperbolic (h : WordHyperbolic G) :
    ∃ R, P.HasUniformEscape R := by
  obtain ⟨δ, hd⟩ := P.wordHyperbolic_iff.mp h
  obtain ⟨R, hr⟩ := exists_nat_gt (2 * δ)
  refine ⟨R, fun x ↦ ?_⟩
  obtain ⟨g, hg, he⟩ := P.escape_of_bound hd hr x
  exact ⟨g, hg.le, he⟩

end

theorem HasUnboundedDepth.not_wordHyperbolic {P : Generators G ι} [Finite ι]
    (h : P.HasUnboundedDepth) : ¬WordHyperbolic G := by
  have := h.infinite
  intro hh
  obtain ⟨R, hR⟩ := P.uniformEscape_of_wordHyperbolic hh
  exact h.not_uniform R hR

end Group.Generators
