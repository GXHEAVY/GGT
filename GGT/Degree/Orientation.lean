/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Degree.Localisation
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Cohomological orientations and the degree of a continuous map

**Source.** Clara Löh, *Geometric Group Theory* (2022),
[Corollary 5.2.15](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=144)
uses the action on top integral homology. We use the dual convention, pullback
on top integral cohomology. An orientation is given by a generator with
compatible compactly supported local representatives on a basis of balls.
See [Hatcher, Algebraic Topology, §3.3, p. 244](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf#page=60)
for the compact support convention in singular cohomology. We use the
Alexander–Spanier convention described in the cochain module.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace AlexanderSpanier

/-- A cohomological orientation in dimension n on a closed connected space.
The representatives of the local orientation on nested basis elements agree
up to a coboundary with primitive supported in the larger one. -/
structure Orientation (X : Type*) [TopologicalSpace X] (n : ℕ) where
  /-- Representative of the global orientation class. -/
  top : Cochain X (n + 1)
  closed : Agree (δ top) 0
  generator : ∀ a : Cochain X (n + 1), Agree (δ a) 0 →
    ∃! d : ℤ, Exact (a - d • top)
  /-- A basis of simply connected open sets, for instance coordinate balls. -/
  basis : Set (Set X)
  isOpen : ∀ U ∈ basis, IsOpen U
  simple : ∀ U ∈ basis, IsSimplyConnected U
  small : ∀ x, ∀ W ∈ 𝓝 x, ∃ U ∈ basis, x ∈ U ∧ U ⊆ W
  /-- Local representatives, extended by zero. -/
  rep : Set X → Cochain X (n + 1)
  supported : ∀ U ∈ basis, Supported U (rep U)
  global : ∀ U ∈ basis, Exact (top - rep U)
  compatible : ∀ U ∈ basis, ∀ V ∈ basis, V ⊆ U → ExactIn U (rep U - rep V)

namespace Orientation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  (A : Orientation X n) (B : Orientation Y n) (f : C(X, Y))

/-- The integer multiplying the source generator in the pullback of the target generator. -/
theorem existsUnique_degree : ∃! d : ℤ, Exact (pull f B.top - d • A.top) := by
  apply A.generator
  rw [δ_pull]
  intro x
  obtain ⟨U, hu, he⟩ := B.closed (f x)
  exact ⟨f ⁻¹' U, f.continuous.continuousAt hu, fun v hv ↦ he (f ∘ v) hv⟩

def degree : ℤ := (A.existsUnique_degree B f).choose

theorem degree_spec : Exact (pull f B.top - A.degree B f • A.top) :=
  (A.existsUnique_degree B f).choose_spec.1

theorem degree_zero_iff : A.degree B f = 0 ↔ Exact (pull f B.top) := by
  constructor
  · intro h
    simpa [h] using A.degree_spec B f
  · intro h
    exact (A.existsUnique_degree B f).unique (A.degree_spec B f) (by simpa using h)

theorem degree_id : A.degree A (.id X) = 1 := by
  apply (A.existsUnique_degree A (.id X)).unique (A.degree_spec A (.id X))
  change Exact (A.top - (1 : ℤ) • A.top)
  simpa using (exact_zero (n := n) (X := X))

theorem nonexact_rep (h : A.degree B f ≠ 0) {U : Set Y} (hu : U ∈ B.basis) :
    ¬ Exact (pull f (B.rep U)) := by
  have he : Exact (pull f B.top - pull f (B.rep U)) :=
    (B.global U hu).pullback f.continuous
  exact fun hh ↦ h ((A.degree_zero_iff B f).mpr ((exact_iff_of_sub he).mpr hh))

end Orientation

end AlexanderSpanier
