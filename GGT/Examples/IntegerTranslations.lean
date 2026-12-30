/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.QuasiActionClass
public import Mathlib.Topology.Instances.Int
public import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Linarith

/-!
# A geometric quasi-action with full kernel

**Source.** Druţu and Kapovich, *Geometric Group Theory*,
[Exercise 8.62, p. 274](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=294).
We use integer translations on the real line. The bound for membership
in the kernel is allowed to depend on the translation.
-/

@[expose] public section

open Metric

namespace IntegerTranslations

/-- Translation by an integer, with the group written multiplicatively. -/
def shift (g : Multiplicative ℤ) (x : ℝ) : ℝ := (g.toAdd : ℝ) + x

theorem action : QuasiAction shift := by
  refine ⟨⟨1, 0, le_rfl, le_rfl, ?_⟩, ⟨0, le_rfl, ?_⟩, ⟨0, le_rfl, ?_⟩⟩
  · intro g x y
    simp [shift, Real.dist_eq]
  · simp [shift]
  · simp [shift, add_assoc]

theorem displacement (g : Multiplicative ℤ) (x : ℝ) :
    dist (shift g x) x = |(g.toAdd : ℝ)| := by
  simp [shift, Real.dist_eq]

/-- The exact maps distinguish all translations, even at one point. -/
theorem injective (x : ℝ) : Function.Injective (fun g ↦ shift g x) := by
  intro g h he
  have e : (g.toAdd : ℝ) = h.toAdd := add_right_cancel he
  exact Multiplicative.toAdd.injective (by exact_mod_cast e)

theorem proper : QuasiAction.MetricallyProper shift := by
  intro x r
  apply ((isCompact_closedBall (0 : ℤ) r).finite_of_discrete.image Multiplicative.ofAdd).subset
  intro g hg
  refine ⟨g.toAdd, ?_, rfl⟩
  simpa [mem_closedBall, Int.dist_eq, displacement] using (show dist (shift g x) x ≤ r from hg)

theorem cobounded : QuasiAction.Cobounded shift := by
  refine ⟨0, 1, zero_le_one, fun y ↦ ⟨Multiplicative.ofAdd ⌊y⌋, ?_⟩⟩
  rw [dist_comm, Real.dist_eq]
  change |y - ((⌊y⌋ : ℝ) + 0)| ≤ 1
  rw [add_zero, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith only [Int.lt_floor_add_one y]

theorem full_kernel : action.toQI.ker = ⊤ := by
  apply top_unique
  intro g _
  exact (action.mem_ker_toQI g).mpr
    ⟨|(g.toAdd : ℝ)|, abs_nonneg _, fun x ↦ (displacement g x).le⟩

end IntegerTranslations
