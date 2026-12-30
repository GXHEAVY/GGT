/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.IntegerTranslations

/-!
# Testing the kernel on the real line

**Source.** Druţu and Kapovich,
[Exercises 8.61–62, p. 274](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=294).
-/

open Metric CategoryTheory

variable {G X : Type*} [Group G] [MetricSpace X] {p : G → X → X}

example (hp : QuasiAction p) (g h : G) :
    (hp.toQI (g * h)).asIso.hom = (hp.toQI h).asIso.hom ≫ (hp.toQI g).asIso.hom := by
  rw [map_mul]
  rfl

example (hp : QuasiAction p) (g : G) :
    g ∈ hp.toQI.ker ↔ ∃ r : ℝ, 0 ≤ r ∧ ∀ x, dist (p g x) x ≤ r :=
  hp.mem_ker_toQI g

open IntegerTranslations

example : ∃ p : Multiplicative ℤ → ℝ → ℝ, ∃ hp : QuasiAction p,
    QuasiAction.MetricallyProper p ∧ QuasiAction.Cobounded p ∧
    (∀ x, Function.Injective (fun g ↦ p g x)) ∧ hp.toQI.ker = ⊤ :=
  ⟨shift, action, proper, cobounded, injective, full_kernel⟩

-- The kernel is the whole group, yet no single radius suffices.
example (r : ℝ) : ∃ g ∈ action.toQI.ker, ∀ x, r < dist (shift g x) x := by
  obtain ⟨n, hn⟩ := exists_nat_gt r
  refine ⟨Multiplicative.ofAdd (n : ℤ), by simp [full_kernel], fun x ↦ ?_⟩
  rw [displacement]
  change r < |((n : ℤ) : ℝ)|
  simpa using hn.trans_le (le_abs_self (n : ℝ))
