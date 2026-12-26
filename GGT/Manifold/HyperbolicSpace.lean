/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.GCongr

/-!
# Hyperbolic space in upper half-space coordinates

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Definition 4.4.11](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=119)
uses real hyperbolic space as the model. We extend the upper half-space formula
in [A. Felikson, Geometry, Figure 126](https://www.maths.dur.ac.uk/users/anna.felikson/Geometry/Geometry24/notes.pdf#page=141)
from dimension three to arbitrary positive dimension. Projecting horizontal
coordinates to a distance function reduces the triangle inequality to
[Mathlib's half-plane](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Analysis/Complex/UpperHalfPlane/Metric.lean).
-/

@[expose] public section

noncomputable section

namespace Metric

open Real
open scoped UpperHalfPlane

/-- Upper half-space over a horizontal metric space. -/
@[ext] structure HalfSpace (X : Type*) where
  base : X
  height : ℝ
  pos : 0 < height

namespace HalfSpace

variable {X : Type*} [MetricSpace X]

/-- Projection to the half-plane using horizontal distance from a fixed point. -/
def project (a : X) (x : HalfSpace X) : ℍ :=
  ⟨⟨dist x.base a, x.height⟩, x.pos⟩

def distance (x y : HalfSpace X) : ℝ := dist (project x.base x) (project x.base y)

theorem cosh_project (a : X) (x y : HalfSpace X) :
    cosh (dist (project a x) (project a y)) =
      ((dist x.base a - dist y.base a) ^ 2 + x.height ^ 2 + y.height ^ 2) /
        (2 * x.height * y.height) :=
  UpperHalfPlane.cosh_dist' _ _

theorem cosh_distance (x y : HalfSpace X) :
    cosh (distance x y) =
      (dist x.base y.base ^ 2 + x.height ^ 2 + y.height ^ 2) / (2 * x.height * y.height) := by
  rw [distance, cosh_project, dist_self, zero_sub, neg_sq, dist_comm y.base]

theorem project_le (a : X) (x y : HalfSpace X) :
    dist (project a x) (project a y) ≤ distance x y := by
  apply (cosh_strictMonoOn.le_iff_le dist_nonneg (show 0 ≤ distance x y from dist_nonneg)).mp
  rw [cosh_project, cosh_distance]
  have h := sq_le_sq.mpr ((abs_dist_sub_le x.base y.base a).trans (le_abs_self _))
  have hx := x.pos
  have hy := y.pos
  gcongr

instance : MetricSpace (HalfSpace X) where
  dist := distance
  dist_self x := dist_self _
  dist_comm x y := by
    apply cosh_strictMonoOn.injOn (show 0 ≤ distance x y from dist_nonneg)
      (show 0 ≤ distance y x from dist_nonneg)
    rw [cosh_distance, cosh_distance, dist_comm x.base, add_right_comm, mul_right_comm]
  dist_triangle x y z :=
    (dist_triangle (project x.base x) (project x.base y) (project x.base z)).trans
      (add_le_add le_rfl (project_le x.base y z))
  eq_of_dist_eq_zero {x y} h := by
    have he : project x.base x = project x.base y := dist_eq_zero.mp h
    have hb : dist x.base x.base = dist y.base x.base := congrArg UpperHalfPlane.re he
    rw [dist_self] at hb
    exact HalfSpace.ext (dist_eq_zero.mp hb.symm).symm (congrArg UpperHalfPlane.im he)

theorem cosh_dist (x y : HalfSpace X) :
    cosh (dist x y) =
      (dist x.base y.base ^ 2 + x.height ^ 2 + y.height ^ 2) / (2 * x.height * y.height) :=
  cosh_distance x y

end HalfSpace

/-- The positive-dimensional real hyperbolic models, with a point in dimension zero. -/
def HyperbolicSpace : ℕ → Type
  | 0 => Unit
  | n + 1 => HalfSpace (EuclideanSpace ℝ (Fin n))

instance (n : ℕ) : MetricSpace (HyperbolicSpace n) := by
  cases n with
  | zero => exact inferInstanceAs (MetricSpace Unit)
  | succ n => exact inferInstanceAs (MetricSpace (HalfSpace (EuclideanSpace ℝ (Fin n))))

end Metric
