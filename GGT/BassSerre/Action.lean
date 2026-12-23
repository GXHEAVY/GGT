/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.CosetGraph
public import GGT.Tree.Action

/-!
# Elements and finite subgroups acting on a coset tree

**Sources.** *Groups acting on trees*,
[Corollary 4.15](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf) and
Figà-Talamanca and Nebbia,
[Theorem 3.2](https://assets.cambridge.org/97805214/24448/excerpt/9780521424448_excerpt.pdf#page=7).
The action preserves the two vertex types, so it has no inversions.
-/

@[expose] public section

namespace BassSerre

open SimpleGraph MulAction

variable {G : Type*} [Group G] (A B : Subgroup G)

/-- The automorphism induced by left multiplication on both types of cosets. -/
def act (g : G) : graph A B ≃g graph A B :=
  (invariant A B).aut g

theorem not_invertsEdge (g : G) : ¬ InvertsEdge (act A B g) :=
  fun ⟨v, hv, _⟩ ↦ no_inversion A B g v hv

theorem fixed_iff (h : G) :
    (∃ x, act A B h x = x) ↔ ∃ g, g⁻¹ * h * g ∈ A ∨ g⁻¹ * h * g ∈ B := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨g, rfl | rfl⟩ := vertex_cases A B x
    · change h • (g • left A B 1) = _ at hx
      rw [smul_left, mul_one, smul_left, eq_comm, left_eq, ← mul_assoc] at hx
      exact ⟨g, .inl hx⟩
    · change h • (g • right A B 1) = _ at hx
      rw [smul_right, mul_one, smul_right, eq_comm, right_eq, ← mul_assoc] at hx
      exact ⟨g, .inr hx⟩
  · rintro ⟨g, hg | hg⟩
    · exact ⟨left A B g, ((left_eq A B g (h * g)).mpr (by rwa [← mul_assoc])).symm⟩
    · exact ⟨right A B g, ((right_eq A B g (h * g)).mpr (by rwa [← mul_assoc])).symm⟩

/-- Elements outside all conjugates of the two factors translate a line. -/
theorem translates_iff (t : (graph A B).IsTree) (h : G) :
    (∃ l m, TranslatesLine (act A B h) l m) ↔
      ∀ g, g⁻¹ * h * g ∉ A ∧ g⁻¹ * h * g ∉ B := by
  have he := not_congr (fixed_iff A B h)
  simp only [not_exists, not_or] at he
  rw [← he, ← not_exists]
  exact t.translates_iff_no_fixed (not_invertsEdge A B h)

/-- Multiplying elements on opposite sides, both outside their intersection,
gives a translation by two edges. The axis contains the base vertex of type A. -/
theorem product_translates (t : (graph A B).IsTree) {a b : G}
    (ha : a ∈ A) (ha' : a ∉ B) (hb : b ∈ B) (hb' : b ∉ A) :
    ∃ l, TranslatesLine (act A B (a * b)) l 2 ∧ l 0 = left A B 1 := by
  have e₁ := (left_eq A B 1 a).mpr (by simpa using ha)
  have e₂ := (right_eq A B a (a * b)).mpr (by simpa using hb)
  apply t.translatesLine_of_two_steps (y := right A B a)
  · rw [e₁]
    exact adj _ _ _
  · change (graph A B).Adj _ ((a * b) • left A B 1)
    rw [smul_left, mul_one, e₂]
    exact (adj _ _ _).symm
  · change left A B 1 ≠ (a * b) • left A B 1
    rw [smul_left, mul_one, ne_eq, left_eq, inv_one, one_mul, A.mul_mem_cancel_left ha]
    exact hb'
  · change right A B a ≠ (a * b) • right A B a
    rw [smul_right, ne_eq, right_eq, ← mul_assoc, inv_mul_cancel_left, B.mul_mem_cancel_left hb]
    exact ha'

/-- The same conjugator works for all elements of a finite subgroup. -/
theorem finite_subgroup (t : (graph A B).IsTree) (K : Subgroup G) [Finite K] :
    ∃ g, K ≤ A.map (MulAut.conj g).toMonoidHom ∨ K ≤ B.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨x, hK⟩ := t.finite_subgroup_le_stabilizer (invariant A B) K
    (fun k _ ↦ not_invertsEdge A B k)
  obtain ⟨g, rfl | rfl⟩ := vertex_cases A B x
  · rw [smul_left, mul_one, stabilizer_left] at hK
    exact ⟨g, .inl hK⟩
  · rw [smul_right, mul_one, stabilizer_right] at hK
    exact ⟨g, .inr hK⟩

end BassSerre
