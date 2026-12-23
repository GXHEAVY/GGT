/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.BassSerre.Action
public import GGT.BassSerre.Incidence
public import GGT.Ends.Line
public import GGT.Ends.Commensurated
public import GGT.Ends.Orbit
public import GGT.Tree.Ends
public import Mathlib.GroupTheory.Index

/-!
# Ends of groups acting on a two-colour coset tree

**Sources.** *Groups acting on trees*,
[Theorem 4.7](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf)
and Druţu and Kapovich,
[Exercise 9.4 and Lemma 9.5](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=308).
We treat both the line and the case where every edge has a branching endpoint.
For infinite vertex groups we use
[Conner and Mihalik, Theorem 1.2](https://msp.org/agt/2014/14-6/agt-v14-n6-p12-p.pdf#page=3).
-/

@[expose] public section

namespace BassSerre

open SimpleGraph MulAction Subgroup

variable {G : Type*} [Group G] (A B : Subgroup G)

theorem left_degree (g : G) :
    ((graph A B).neighborSet (left A B g)).ncard = B.relIndex A :=
  (Nat.card_congr (leftNeighbors A B g)).symm

theorem right_degree (g : G) :
    ((graph A B).neighborSet (right A B g)).ncard = A.relIndex B :=
  (Nat.card_congr (rightNeighbors A B g)).symm

theorem neighbor_relIndex (x : Vertex A B) :
    ((graph A B).neighborSet x).ncard = B.relIndex A ∨
      ((graph A B).neighborSet x).ncard = A.relIndex B := by
  obtain ⟨g, rfl | rfl⟩ := vertex_cases A B x
  · rw [smul_left, mul_one]
    exact .inl (left_degree A B g)
  · rw [smul_right, mul_one]
    exact .inr (right_degree A B g)

/-- Positive natural-number degrees exclude infinite coset spaces. -/
@[instance_reducible]
noncomputable def locallyFinite_of_relIndex (ha : 0 < B.relIndex A) (hb : 0 < A.relIndex B) :
    (graph A B).LocallyFinite := fun x ↦ by
  have hf : ((graph A B).neighborSet x).Finite := by
    apply Set.finite_of_ncard_pos
    rcases neighbor_relIndex A B x with he | he <;> omega
  exact hf.fintype

theorem stabilizer_left_one : stabilizer G (left A B 1) = A := by
  ext x
  rw [mem_stabilizer_iff, smul_left, mul_one, eq_comm, left_eq, inv_one, one_mul]

variable (t : (graph A B).IsTree)
include t

theorem exists_translation (ha' : ¬ A ≤ B) (hb' : ¬ B ≤ A) :
    ∃ g l, TranslatesLine ((invariant A B).aut g) l 2 ∧ l 0 = left A B 1 := by
  obtain ⟨a, h₁, h₂⟩ := Set.not_subset.mp (show ¬ (A : Set G) ⊆ B from ha')
  obtain ⟨b, h₃, h₄⟩ := Set.not_subset.mp (show ¬ (B : Set G) ⊆ A from hb')
  obtain ⟨l, hl, he⟩ := product_translates A B t h₁ h₂ h₃ h₄
  exact ⟨a * b, l, hl, he⟩

/-- Infinite stabilisers can force one group end for both line and branching trees. -/
theorem one_end [Infinite A] (ha : 2 ≤ B.relIndex A) (hb : 2 ≤ A.relIndex B)
    (hfg : A.FG) {ι : Type*} (P : Group.Generators G ι) :
    Nat.card (mulCayley (Set.range P.val)).end = 1 := by
  let := locallyFinite_of_relIndex A B (by omega) (by omega)
  obtain ⟨g, l, h, he⟩ := exists_translation A B t
    (by rw [← relIndex_eq_one]; omega) (by rw [← relIndex_eq_one]; omega)
  have ho := h.infinite_orbit 0
  rw [he] at ho
  have : Infinite (stabilizer G (left A B 1)) := by rw [stabilizer_left_one]; infer_instance
  exact (invariant A B).one_end t.connected (left A B 1) (by rwa [stabilizer_left_one]) P

theorem card_tree_ends (ha : B.relIndex A = 2) (hb : A.relIndex B = 2) :
    Nat.card (graph A B).end = 2 := by
  have ha' : ¬ A ≤ B := by rw [← relIndex_eq_one, ha]; decide
  have hb' : ¬ B ≤ A := by rw [← relIndex_eq_one, hb]; decide
  obtain ⟨_, _, hl, _⟩ := exists_translation A B t ha' hb'
  apply hl.1.card_ends
  apply hl.1.surjective_of_degree_two t.connected
  intro x
  rcases neighbor_relIndex A B x with h | h <;> omega

theorem uncountable_tree_ends (ha : 2 ≤ B.relIndex A) (hb : 2 ≤ A.relIndex B)
    (h : 3 ≤ B.relIndex A ∨ 3 ≤ A.relIndex B) : Uncountable (graph A B).end := by
  apply t.uncountable_ends_of_branching
  · intro x
    rcases neighbor_relIndex A B x with he | he <;> omega
  · rintro _ _ ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rwa [left_degree, right_degree]
    · rw [right_degree, left_degree]
      exact h.symm

variable [Finite A] [Finite B] {ι : Type*} [Finite ι] (P : Group.Generators G ι)

omit t [Finite ι] in
/-- If one vertex group contains the other, the ambient group is finite. -/
theorem isEmpty_ends (hs : A ⊔ B = ⊤) (h : B.relIndex A = 1 ∨ A.relIndex B = 1) :
    IsEmpty (mulCayley (Set.range P.val)).end := by
  have hf : Finite (⊤ : Subgroup G) := by
    rw [relIndex_eq_one, relIndex_eq_one] at h
    rw [← hs]
    rcases h with h | h
    · rw [sup_eq_right.mpr h]; infer_instance
    · rw [sup_eq_left.mpr h]; infer_instance
  have := Finite.of_equiv _ (topEquiv (G := G)).toEquiv
  exact isEmpty_end_of_finite _

/-- Finite vertex groups make the orbit map a quasi-isometry. -/
theorem exists_ends_equiv :
    Nonempty ((mulCayley (Set.range P.val)).end ≃ (graph A B).end) := by
  let := Nat.finite_of_card_ne_zero (show Nat.card (orbitRel.Quotient G (Vertex A B)) ≠ 0
    by rw [card_vertex_orbits]; decide)
  let := locallyFinite_of_relIndex A B index_pos index_pos
  have : Finite (stabilizer G (left A B 1)) := by rw [stabilizer_left_one]; infer_instance
  obtain ⟨F, _⟩ := (invariant A B).exists_ends_equiv t.connected (left A B 1) P
  exact ⟨F⟩

theorem card_ends (ha : B.relIndex A = 2) (hb : A.relIndex B = 2) :
    Nat.card (mulCayley (Set.range P.val)).end = 2 := by
  obtain ⟨F⟩ := exists_ends_equiv A B t P
  exact (Nat.card_congr F).trans (card_tree_ends A B t ha hb)

theorem uncountable_ends (ha : 2 ≤ B.relIndex A) (hb : 2 ≤ A.relIndex B)
    (h : 3 ≤ B.relIndex A ∨ 3 ≤ A.relIndex B) :
    Uncountable (mulCayley (Set.range P.val)).end := by
  obtain ⟨F⟩ := exists_ends_equiv A B t P
  have := uncountable_tree_ends A B t ha hb h
  exact F.symm.injective.uncountable

end BassSerre
