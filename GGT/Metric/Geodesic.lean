/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Geodesics and quasi-geodesics on real intervals

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definitions 4.3.1 and 4.3.4](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=106).
We retain the exact constants of the interval inequalities. The subdivision in
[Proposition 4.4.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=112)
uses positive additive error. We take one extra step at integral ratios so
that a zero length interval also gives a positive number of steps.
-/

@[expose] public section

namespace Metric

open Set

variable {X : Type*} [PseudoMetricSpace X] {c b a z : ℝ}

/-- A geodesic of length `L` with prescribed endpoints. -/
def GeodesicBetween (x y : X) {L : ℝ} (hL : 0 ≤ L) (γ : Icc (0 : ℝ) L → X) : Prop :=
  Isometry γ ∧ γ ⟨0, le_rfl, hL⟩ = x ∧ γ ⟨L, hL, le_rfl⟩ = y

/-- Every pair can be joined by an isometrically parametrised real interval. -/
def GeodesicSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y : X, ∃ (L : ℝ) (hL : 0 ≤ L) (γ : Icc (0 : ℝ) L → X), GeodesicBetween x y hL γ

/-- A quasi-geodesic with fixed constants and endpoints. Continuity is not required. -/
def QuasiGeodesicBetween (c b : ℝ) (x y : X) (haz : a ≤ z) (γ : Icc a z → X) : Prop :=
  γ ⟨a, le_rfl, haz⟩ = x ∧ γ ⟨z, haz, le_rfl⟩ = y ∧
    ∀ s t, dist s t / c - b ≤ dist (γ s) (γ t) ∧ dist (γ s) (γ t) ≤ c * dist s t + b

/-- All pairs admit quasi-geodesics with the same constants. -/
def QuasiGeodesicSpace (X : Type*) [PseudoMetricSpace X] (c b : ℝ) : Prop :=
  0 < c ∧ 0 ≤ b ∧ ∀ x y : X,
    ∃ (a z : ℝ) (haz : a ≤ z) (γ : Icc a z → X), QuasiGeodesicBetween c b x y haz γ

theorem GeodesicSpace.quasiGeodesicSpace (h : GeodesicSpace X) (hb : 0 ≤ b) :
    QuasiGeodesicSpace X 1 b := by
  refine ⟨zero_lt_one, hb, fun x y ↦ ?_⟩
  obtain ⟨L, hL, γ, hi, hx, hy⟩ := h x y
  refine ⟨0, L, hL, γ, hx, hy, fun s t ↦ ?_⟩
  rw [hi.dist_eq, div_one, one_mul]
  exact ⟨sub_le_self _ hb, le_add_of_nonneg_right hb⟩

/-- Sample an interval at spacing `d`, clipping the last point to the right endpoint. -/
theorem interval_steps (haz : a ≤ z) {d : ℝ} (hd : 0 < d) :
    ∃ (n : ℕ) (t : ℕ → Icc a z), 0 < n ∧ (n : ℝ) ≤ (z - a) / d + 1 ∧
      t 0 = ⟨a, le_rfl, haz⟩ ∧ t n = ⟨z, haz, le_rfl⟩ ∧
      ∀ i, dist (t i) (t (i + 1)) ≤ d := by
  let n := ⌊(z - a) / d⌋₊ + 1
  let t (i : ℕ) : Icc a z :=
    ⟨min (a + i * d) z, le_min (le_add_of_nonneg_right (by positivity)) haz, min_le_right _ _⟩
  have hn : (z - a) / d < n := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((z - a) / d)
  refine ⟨n, t, Nat.succ_pos _, ?_, Subtype.ext ?_, Subtype.ext ?_, fun i ↦ ?_⟩
  · simp only [n, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (div_nonneg (sub_nonneg.mpr haz) hd.le)) _
  · simp [t, min_eq_left haz]
  · exact min_eq_right (by linarith only [(div_lt_iff₀ hd).mp hn])
  · change dist (min (a + i * d) z) (min (a + ↑(i + 1) * d) z) ≤ d
    rw [Real.dist_eq, abs_le, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rcases le_total z (a + i * d) with h | h
    · rw [min_eq_right h, min_eq_right (by linarith)]
      constructor <;> linarith
    · rw [min_eq_left h]
      have h₁ := min_le_left (a + (i * d + d)) z
      have h₂ : a + i * d ≤ min (a + (i * d + d)) z := le_min (by linarith) h
      constructor <;> linarith

/-- A chain of steps of size at most `2b`, with a linear length bound. -/
theorem QuasiGeodesicSpace.steps (h : QuasiGeodesicSpace X c b) (hb : 0 < b) (x y : X) :
    ∃ (n : ℕ) (p : ℕ → X), 0 < n ∧
      (n : ℝ) ≤ (dist x y + b) * c / (b / c) + 1 ∧
      p 0 = x ∧ p n = y ∧ ∀ i, dist (p i) (p (i + 1)) ≤ 2 * b := by
  obtain ⟨hc, _, h⟩ := h
  obtain ⟨a, z, haz, γ, hx, hy, hg⟩ := h x y
  obtain ⟨n, t, hn, hlen, h₀, h₁, ht⟩ := interval_steps haz (div_pos hb hc)
  refine ⟨n, γ ∘ t, hn, hlen.trans (add_le_add_left ?_ _), by simp [h₀, hx],
    by simp [h₁, hy], fun i ↦ (hg _ _).2.trans ?_⟩
  · apply div_le_div_of_nonneg_right _ (div_pos hb hc).le
    have hl := (hg ⟨z, haz, le_rfl⟩ ⟨a, le_rfl, haz⟩).1
    rw [hx, hy, dist_comm y, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr haz)]
      at hl
    exact (div_le_iff₀ hc).mp (sub_le_iff_le_add.mp hl)
  · have hi := (le_div_iff₀ hc).mp (ht i)
    linarith only [hi]

end Metric
