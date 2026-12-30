/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.QuasiIsometry
public import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quasi-actions and changes of space

**Source.** Druţu and Kapovich, *Geometric Group Theory*,
[Definitions 8.58 and 8.60](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=293)
and [Lemma 8.63](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=294).
We work with pseudometrics. The group laws up to bounded error recover
the reverse distance estimate and coarse density uniformly in the group element.
-/

@[expose] public section

namespace Metric

variable {G X Y : Type*} [Group G] [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A left quasi-action. Each bound must work for the whole group. -/
structure QuasiAction (p : G → X → X) : Prop where
  /-- A common affine bound on the increase in distance. -/
  upper : ∃ a b : ℝ, 1 ≤ a ∧ 0 ≤ b ∧ ∀ g x y, dist (p g x) (p g y) ≤ a * dist x y + b
  /-- The identity moves points a bounded distance. -/
  one : ∃ r : ℝ, 0 ≤ r ∧ ∀ x, dist (p 1 x) x ≤ r
  /-- A common bound on the failure of the multiplication law. -/
  mul : ∃ s : ℝ, 0 ≤ s ∧ ∀ g h x, dist (p (g * h) x) (p g (p h x)) ≤ s

namespace QuasiAction

variable {p : G → Y → Y}

/-- Every element acts as a coarse inverse to the map for its inverse. -/
theorem inverse_bound (hp : QuasiAction p) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ g x, dist (p g (p g⁻¹ x)) x ≤ r := by
  obtain ⟨r, hr, h⟩ := hp.one
  obtain ⟨s, hs, k⟩ := hp.mul
  refine ⟨s + r, add_nonneg hs hr, fun g x ↦ ?_⟩
  have hstep := k g g⁻¹ x
  rw [mul_inv_cancel, dist_comm] at hstep
  exact (dist_triangle _ (p 1 x) _).trans (add_le_add hstep (h x))

/-- Both affine bounds and a density radius can be chosen simultaneously. -/
theorem bounds (hp : QuasiAction p) :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 ≤ b ∧ ∀ g,
      (∀ x y, dist (p g x) (p g y) ≤ a * dist x y + b ∧
        dist x y ≤ a * dist (p g x) (p g y) + b) ∧ ∀ y, ∃ x, dist (p g x) y ≤ b := by
  obtain ⟨a, b, ha, hb, h⟩ := hp.upper
  obtain ⟨r, hr, k⟩ := hp.inverse_bound
  have hinv (g : G) (x : Y) : dist (p g⁻¹ (p g x)) x ≤ r := by
    simpa using k g⁻¹ x
  refine ⟨a, b + 2 * r, ha, by positivity, fun g ↦ ⟨fun x y ↦ ⟨?_, ?_⟩,
    fun y ↦ ⟨p g⁻¹ y, ?_⟩⟩⟩
  · linarith only [h g x y, hr]
  · linarith only [dist_triangle (p g⁻¹ (p g x)) (p g⁻¹ (p g y)) y,
      dist_triangle x (p g⁻¹ (p g x)) y, dist_comm x (p g⁻¹ (p g x)),
      hinv g x, hinv g y, h g⁻¹ (p g x) (p g y)]
  · linarith only [k g y, hr, hb]

theorem quasiIsometry (hp : QuasiAction p) (g : G) : QuasiIsometry (p g) := by
  obtain ⟨a, b, ha, hb, h⟩ := hp.bounds
  exact ⟨⟨a, b, ha, hb, (h g).1⟩, b, hb, (h g).2⟩

end QuasiAction

variable {f : X → Y} {u : Y → X}

/-- A chosen coarse inverse has an affine upper bound. -/
theorem QuasiInverse.upper (hi : QuasiInverse f u) (hf : QuasiIsometricEmbedding f) :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 ≤ b ∧ ∀ y z, dist (u y) (u z) ≤ a * dist y z + b := by
  obtain ⟨a, b, ha, hb, h⟩ := hf
  obtain ⟨r, k⟩ := hi
  have ha' := zero_le_one.trans ha
  refine ⟨a, a * (2 * |r|) + b, ha, by positivity, fun y z ↦ ?_⟩
  have hdist : dist (f (u y)) (f (u z)) ≤ dist y z + 2 * |r| := by
    linarith only [dist_triangle (f (u y)) y (f (u z)), dist_triangle y z (f (u z)),
      dist_comm z (f (u z)), (k (u y) y).2, (k (u z) z).2, le_abs_self r]
  linarith only [(h (u y) (u z)).2, mul_le_mul_of_nonneg_left hdist ha']

namespace QuasiAction

variable {p : G → Y → Y}

/-- Transport a quasi-action across a quasi-isometry with any given coarse inverse. -/
theorem transport (hp : QuasiAction p) (hf : QuasiIsometricEmbedding f)
    (hi : QuasiInverse f u) : QuasiAction (fun g x ↦ u (p g (f x))) := by
  obtain ⟨c, d, hc, hd, hu⟩ := hi.upper hf
  obtain ⟨a, b, ha, hb, h⟩ := hf
  obtain ⟨l, k, hl, hk, hmap⟩ := hp.upper
  obtain ⟨e, he, hone⟩ := hp.one
  obtain ⟨s, hs, hmul⟩ := hp.mul
  obtain ⟨r, hr⟩ := hi
  have hc' := zero_le_one.trans hc
  have hl' := zero_le_one.trans hl
  constructor
  · refine ⟨c * (l * a), c * (l * b + k) + d,
      one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le hl ha),
      by positivity, fun g x y ↦ ?_⟩
    have step := (hmap g (f x) (f y)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (h x y).1 hl') k)
    linarith only [hu (p g (f x)) (p g (f y)), mul_le_mul_of_nonneg_left step hc']
  · refine ⟨c * e + d + |r|, by positivity, fun x ↦ ?_⟩
    exact (dist_triangle _ (u (f x)) _).trans (add_le_add
      ((hu _ _).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hone (f x)) hc') d))
      ((hr x (f x)).1.trans (le_abs_self _)))
  · refine ⟨c * (s + (l * |r| + k)) + d, by positivity, fun g j x ↦ ?_⟩
    have hround := (hr x (p j (f x))).2.trans (le_abs_self _)
    rw [dist_comm] at hround
    have step := (dist_triangle (p (g * j) (f x)) (p g (p j (f x)))
      (p g (f (u (p j (f x)))))).trans (add_le_add (hmul g j (f x))
        ((hmap g _ _).trans (add_le_add_left (mul_le_mul_of_nonneg_left hround hl') k)))
    exact (hu _ _).trans (add_le_add_left (mul_le_mul_of_nonneg_left step hc') d)

/-- Only finitely many elements move any given point a bounded distance. -/
def MetricallyProper (q : G → X → X) : Prop :=
  ∀ x (r : ℝ), {g | dist (q g x) x ≤ r}.Finite

/-- Some orbit is coarsely dense. -/
def Cobounded (q : G → X → X) : Prop :=
  ∃ x, ∃ r : ℝ, 0 ≤ r ∧ ∀ y, ∃ g, dist (q g x) y ≤ r

omit [Group G] in
/-- Properness of the transported family uses only the forward distance estimate
and bounded error of the composite on the original space. -/
theorem MetricallyProper.transport (h : MetricallyProper p)
    (hf : QuasiIsometricEmbedding f) (hi : QuasiInverse f u) :
    MetricallyProper (fun g x ↦ u (p g (f x))) := by
  obtain ⟨a, b, ha, _, hd⟩ := hf
  obtain ⟨r, hr⟩ := hi
  intro x R
  apply (h (f x) (r + (a * R + b))).subset
  intro g hg
  change dist (u (p g (f x))) x ≤ R at hg
  have step := (hr x (p g (f x))).2
  rw [dist_comm] at step
  exact (dist_triangle _ (f (u (p g (f x)))) _).trans (add_le_add step
    ((hd _ _).1.trans (add_le_add_left (mul_le_mul_of_nonneg_left hg (zero_le_one.trans ha)) b)))

/-- Move the orbit centre back with the chosen coarse inverse. -/
theorem Cobounded.transport (h : Cobounded p) (hp : QuasiAction p)
    (hf : QuasiIsometricEmbedding f) (hi : QuasiInverse f u) :
    Cobounded (fun g x ↦ u (p g (f x))) := by
  obtain ⟨c, d, hc, hd, hu⟩ := hi.upper hf
  obtain ⟨l, k, hl, hk, hmap⟩ := hp.upper
  obtain ⟨y, R, hR, horbit⟩ := h
  obtain ⟨r, hr⟩ := hi
  have hc' := zero_le_one.trans hc
  have hl' := zero_le_one.trans hl
  refine ⟨u y, c * (l * |r| + k + R) + d + |r|, by positivity, fun x ↦ ?_⟩
  obtain ⟨g, hg⟩ := horbit (f x)
  have step := (dist_triangle (p g (f (u y))) (p g y) (f x)).trans (add_le_add
    ((hmap g _ _).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left ((hr x y).2.trans (le_abs_self _)) hl') k)) hg)
  exact ⟨g, (dist_triangle _ (u (f x)) _).trans (add_le_add
    ((hu _ _).trans (add_le_add_left (mul_le_mul_of_nonneg_left step hc') d))
    ((hr x y).1.trans (le_abs_self _)))⟩

end QuasiAction

end Metric
