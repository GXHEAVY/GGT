/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.FiniteSubgroups
public import GGT.Examples.CompleteGraph

/-!
# The rounding term for centres and finite subgroup tests

**Source.** Meintrup and Schick,
[Lemma 6(a) and Corollary 8](https://arxiv.org/pdf/math/0209163#page=3).
-/

open SimpleGraph Group

/-- Both vertices minimise the enclosing radius. With zero product error
the two centres can still be a full edge apart. -/
example : ((⊤ : SimpleGraph Bool).dist false true : ℝ) = 4 * 0 + 1 := by
  simp [dist_top]

example : ((⊤ : SimpleGraph Bool).dist false true : ℝ) ≤ 4 * 0 + 1 := by
  apply (connected_top (V := Bool)).dist_centres_le completeGraph_hasGromovProductBound
    (s := Set.univ) (R := 1)
  · rintro (_ | _) _ <;> simp [dist_top]
  · rintro (_ | _) _ <;> simp [dist_top]
  · rintro (_ | _)
    · exact ⟨true, trivial, by simp [dist_top]⟩
    · exact ⟨false, trivial, by simp [dist_top]⟩

variable {G : Type*} [Group G]

example (h : WordHyperbolic G) :
    ∃ N : ℕ, ∀ H : Subgroup G, Finite H → Nat.card H ≤ N :=
  h.bounded_finite_subgroups

example (h : ∀ n : ℕ, ∃ g : G, IsOfFinOrder g ∧ n < orderOf g) : ¬WordHyperbolic G := by
  intro hh
  obtain ⟨N, hN⟩ := hh.bounded_torsion
  obtain ⟨g, hg, hn⟩ := h N
  exact hn.not_ge (hN g hg)
