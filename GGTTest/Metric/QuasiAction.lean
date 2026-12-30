/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.QuasiAction
public import Mathlib.Topology.Instances.Int
public import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.NormNum

/-!
# Rounding after translation

**Source.** Druţu and Kapovich,
[equation (8.9) and Lemma 8.63](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=294).
We choose a non-invertible coarse inverse to the identity on the integers.
-/

@[expose] public section

open Metric

namespace RoundedTranslation

/-- Integer translation before rounding. -/
def shift (g : Multiplicative ℤ) (x : ℤ) := g.toAdd + x

/-- Round down to the largest even integer at most the input. -/
def down (x : ℤ) := x - x % 2

/-- Integer translation followed by rounding. -/
def step (g : Multiplicative ℤ) (x : ℤ) := down (shift g x)

private theorem shift_action : QuasiAction shift := by
  refine ⟨⟨1, 0, le_rfl, le_rfl, ?_⟩, ⟨0, le_rfl, ?_⟩, ⟨0, le_rfl, ?_⟩⟩
  · intro g x y
    simp [shift, Int.dist_eq]
  · simp [shift]
  · simp [shift, add_assoc]

private theorem rounded : QuasiInverse id down := by
  have h (x : ℤ) : dist (down x) x ≤ 1 := by
    rw [Int.dist_eq']
    norm_cast
    rw [abs_le]
    unfold down
    constructor <;> omega
  exact ⟨1, fun x y ↦ ⟨h x, h y⟩⟩

theorem step_action : QuasiAction step :=
  shift_action.transport (QuasiIsometry.id ℤ).1 rounded

example (g : Multiplicative ℤ) : QuasiIsometry (step g) :=
  step_action.quasiIsometry g

example : QuasiAction.Cobounded step := by
  have h : QuasiAction.Cobounded shift :=
    ⟨0, 0, le_rfl, fun y ↦ ⟨Multiplicative.ofAdd y, by simp [shift]⟩⟩
  exact h.transport shift_action (QuasiIsometry.id ℤ).1 rounded

example : QuasiAction.MetricallyProper step := by
  have h : QuasiAction.MetricallyProper shift := by
    intro x r
    apply ((isCompact_closedBall (0 : ℤ) r).finite_of_discrete.image
      Multiplicative.ofAdd).subset
    intro g hg
    refine ⟨g.toAdd, ?_, rfl⟩
    simpa [shift, mem_closedBall, Int.dist_eq] using (show dist (shift g x) x ≤ r from hg)
  exact h.transport (QuasiIsometry.id ℤ).1 rounded

example : step 1 1 ≠ 1 := by decide

example : let g := Multiplicative.ofAdd (1 : ℤ)
    step (g * g) 0 ≠ step g (step g 0) := by decide

end RoundedTranslation
