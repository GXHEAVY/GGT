/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quasi-isometries

**Source.** Clara Löh, *Geometric Group Theory*,
[Definition 4.1.6](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=95)
defines quasi-isometry using a quasi-inverse. We take quasi-density from
[Proposition 4.1.10](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=97)
as the definition and recover the quasi-inverse criterion in `quasiIsometry_iff`.
See also the earlier Lean treatment in
[Appendix A.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=200).
Here we use two affine upper bounds, one for each distance in terms of the other.
The map need not be continuous or injective.
-/

@[expose] public section

namespace Metric

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
  {f : X → Y} {g : Y → Z}

/-- Distances control each other up to uniform multiplicative and additive errors. -/
def QuasiIsometricEmbedding (f : X → Y) : Prop :=
  ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧ ∀ x y,
    dist (f x) (f y) ≤ A * dist x y + B ∧ dist x y ≤ A * dist (f x) (f y) + B

/-- A quasi-isometry is a quasi-isometric embedding with coarsely dense image. -/
def QuasiIsometry (f : X → Y) : Prop :=
  QuasiIsometricEmbedding f ∧ ∃ R : ℝ, 0 ≤ R ∧ ∀ y, ∃ x, dist (f x) y ≤ R

/-- Both composites move every point by a uniformly bounded distance. -/
def QuasiInverse (f : X → Y) (u : Y → X) : Prop :=
  ∃ R : ℝ, ∀ x y, dist (u (f x)) x ≤ R ∧ dist (f (u y)) y ≤ R

theorem QuasiIsometry.id (X : Type*) [PseudoMetricSpace X] : QuasiIsometry (@id X) :=
  ⟨⟨1, 0, le_rfl, le_rfl, by simp⟩, 0, le_rfl, fun y ↦ ⟨y, by simp⟩⟩

theorem QuasiIsometricEmbedding.comp (hg : QuasiIsometricEmbedding g)
    (hf : QuasiIsometricEmbedding f) : QuasiIsometricEmbedding (g ∘ f) := by
  obtain ⟨a, b, ha, hb, h⟩ := hf
  obtain ⟨c, d, hc, hd, k⟩ := hg
  have ha' : 0 ≤ a := by linarith
  have hc' : 0 ≤ c := by linarith
  refine ⟨a * c, c * b + d + (a * d + b), one_le_mul_of_one_le_of_one_le ha hc,
    by positivity, fun x y ↦ ?_⟩
  simp only [Function.comp_apply]
  constructor
  · linarith only [(k (f x) (f y)).1, mul_le_mul_of_nonneg_left (h x y).1 hc',
      show 0 ≤ a * d + b by positivity]
  · linarith only [(h x y).2, mul_le_mul_of_nonneg_left (k (f x) (f y)).2 ha',
      show 0 ≤ c * b + d by positivity]

theorem QuasiIsometry.comp (hg : QuasiIsometry g) (hf : QuasiIsometry f) :
    QuasiIsometry (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, ?_⟩
  obtain ⟨a, b, ha, hb, h⟩ := hg.1
  obtain ⟨r, hr, u⟩ := hf.2
  obtain ⟨s, hs, v⟩ := hg.2
  have ha' : 0 ≤ a := by linarith
  refine ⟨a * r + b + s, by positivity, fun z ↦ ?_⟩
  obtain ⟨y, hy⟩ := v z
  obtain ⟨x, hx⟩ := u y
  exact ⟨x, (dist_triangle _ (g y) _).trans (add_le_add ((h _ _).1.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hx ha') _)) hy)⟩

/-- Coarse density gives a choice of inverse with controlled distances. -/
theorem QuasiIsometry.exists_quasiInverse (hf : QuasiIsometry f) :
    ∃ u : Y → X, QuasiIsometry u ∧ QuasiInverse f u := by
  obtain ⟨⟨a, b, ha, hb, h⟩, r, hr, hsurj⟩ := hf
  choose u hu using hsurj
  have ha' : 0 ≤ a := by linarith
  have huf (x : X) : dist (u (f x)) x ≤ a * r + b :=
    (h _ _).2.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hu (f x)) ha') _)
  refine ⟨u, ⟨?_, a * r + b, by positivity, fun x ↦ ⟨f x, huf x⟩⟩,
    max (a * r + b) r, fun x y ↦
      ⟨(huf x).trans (le_max_left _ _), (hu y).trans (le_max_right _ _)⟩⟩
  refine ⟨a, b + 2 * a * r + 2 * r, ha, by positivity, fun x y ↦ ?_⟩
  have hxy : dist (f (u x)) (f (u y)) ≤ dist x y + 2 * r := by
    linarith only [dist_triangle (f (u x)) x (f (u y)), dist_triangle x y (f (u y)),
      hu x, hu y, dist_comm y (f (u y))]
  constructor
  · linarith only [(h (u x) (u y)).2, mul_le_mul_of_nonneg_left hxy ha', hr]
  · linarith only [(h (u x) (u y)).1, hu x, hu y, dist_comm x (f (u x)),
      dist_triangle x (f (u x)) y, dist_triangle (f (u x)) (f (u y)) y, mul_nonneg ha' hr]

theorem quasiIsometry_iff :
    QuasiIsometry f ↔ QuasiIsometricEmbedding f ∧
      ∃ u : Y → X, QuasiIsometricEmbedding u ∧ QuasiInverse f u := by
  constructor
  · intro hf
    obtain ⟨u, hu, hi⟩ := hf.exists_quasiInverse
    exact ⟨hf.1, u, hu.1, hi⟩
  · rintro ⟨hf, u, _, r, hr⟩
    exact ⟨hf, max r 0, le_max_right _ _, fun y ↦
      ⟨u y, (hr (u y) y).2.trans (le_max_left _ _)⟩⟩

/-- One positive integral constant suffices for counting at integer radii. -/
theorem QuasiIsometricEmbedding.nat_bounds (hf : QuasiIsometricEmbedding f) :
    ∃ C : ℕ, 0 < C ∧ ∀ x y,
      dist (f x) (f y) ≤ C * dist x y + C ∧ dist x y ≤ C * dist (f x) (f y) + C := by
  obtain ⟨a, b, ha, _, h⟩ := hf
  obtain ⟨C, hC⟩ := exists_nat_gt (max a b)
  obtain ⟨hc, hd⟩ := max_lt_iff.mp hC
  refine ⟨C, by exact_mod_cast (show (0 : ℝ) < C by linarith), fun x y ↦ ?_⟩
  exact ⟨(h x y).1.trans (add_le_add (mul_le_mul_of_nonneg_right hc.le dist_nonneg) hd.le),
    (h x y).2.trans (add_le_add (mul_le_mul_of_nonneg_right hc.le dist_nonneg) hd.le)⟩

end Metric
