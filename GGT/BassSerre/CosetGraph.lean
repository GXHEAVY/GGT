/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.GroupAction.GraphOrbit
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# The coset graph of two subgroups

**Source.** *Groups acting on trees*,
[Theorems 4.3 and 4.7](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf).
We first separate the conclusions that hold for any two subgroups. Left cosets
of the two subgroups are the two kinds of vertices. Left cosets of their
intersection label the unoriented edges.
-/

@[expose] public section

namespace BassSerre

open SimpleGraph MulAction

variable {G : Type*} [Group G] (A B : Subgroup G)

abbrev Vertex := (G ⧸ A) ⊕ (G ⧸ B)

def left (g : G) : Vertex A B := Sum.inl (g : G ⧸ A)

def right (g : G) : Vertex A B := Sum.inr (g : G ⧸ B)

def graph : SimpleGraph (Vertex A B) where
  Adj x y := ∃ g, x = left A B g ∧ y = right A B g ∨ x = right A B g ∧ y = left A B g
  symm := ⟨by
    rintro _ _ ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨g, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨g, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨by
    rintro _ ⟨g, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;> cases h⟩

theorem adj (g : G) : (graph A B).Adj (left A B g) (right A B g) :=
  ⟨g, Or.inl ⟨rfl, rfl⟩⟩

theorem left_eq (g h : G) : left A B g = left A B h ↔ g⁻¹ * h ∈ A :=
  Sum.inl.injEq _ _ |>.to_iff.trans QuotientGroup.eq

theorem right_eq (g h : G) : right A B g = right A B h ↔ g⁻¹ * h ∈ B :=
  Sum.inr.injEq _ _ |>.to_iff.trans QuotientGroup.eq

@[simp] theorem smul_left (g h : G) : g • left A B h = left A B (g * h) := rfl

@[simp] theorem smul_right (g h : G) : g • right A B h = right A B (g * h) := rfl

/-- Every vertex belongs to one of the two distinguished orbits. -/
theorem vertex_cases (x : Vertex A B) :
    ∃ g : G, x = g • left A B 1 ∨ x = g • right A B 1 := by
  simp only [smul_left, smul_right, mul_one]
  cases x with
  | inl a =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨g, Or.inl rfl⟩
  | inr b =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
    exact ⟨g, Or.inr rfl⟩

theorem invariant : (graph A B).InvariantUnder G := by
  apply InvariantUnder.of_smul_adj
  rintro g _ _ ⟨u, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact adj A B (g * u)
  · exact (adj A B (g * u)).symm

/-- The quotient has exactly two vertices, including when a subgroup is trivial. -/
theorem card_vertex_orbits : Nat.card (orbitRel.Quotient G (Vertex A B)) = 2 := by
  let q := Quotient.mk (orbitRel G (Vertex A B))
  refine Nat.card_eq_two_iff.mpr ⟨q (left A B 1), q (right A B 1), ?_, ?_⟩
  · intro h
    obtain ⟨g, he⟩ := orbitRel_apply.mp (Quotient.exact h)
    cases he
  · apply Set.eq_univ_of_forall
    refine Quotient.ind ?_
    intro x
    obtain ⟨g, rfl | rfl⟩ := vertex_cases A B x
    · exact Or.inl (Quotient.sound (orbitRel_apply.mpr ⟨g, rfl⟩))
    · exact Or.inr (Quotient.sound (orbitRel_apply.mpr ⟨g, rfl⟩))

/-- No element sends a vertex to an adjacent vertex of the other type. -/
theorem no_inversion (g : G) (x : Vertex A B) : ¬ (graph A B).Adj x (g • x) := by
  rintro ⟨u, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;> cases h

theorem stabilizer_left (g : G) :
    stabilizer G (left A B g) = A.map (MulAut.conj g).toMonoidHom := by
  have h : stabilizer G (left A B 1) = A := by
    ext x
    rw [mem_stabilizer_iff, smul_left, mul_one, eq_comm, left_eq, inv_one, one_mul]
  simpa [h] using stabilizer_smul_eq_stabilizer_map_conj g (left A B 1)

theorem stabilizer_right (g : G) :
    stabilizer G (right A B g) = B.map (MulAut.conj g).toMonoidHom := by
  have h : stabilizer G (right A B 1) = B := by
    ext x
    rw [mem_stabilizer_iff, smul_right, mul_one, eq_comm, right_eq, inv_one, one_mul]
  simpa [h] using stabilizer_smul_eq_stabilizer_map_conj g (right A B 1)

def edge (g : G) : Sym2 (Vertex A B) := s(left A B g, right A B g)

theorem edge_eq (g h : G) : edge A B g = edge A B h ↔ g⁻¹ * h ∈ A ⊓ B := by
  rw [edge, edge, Sym2.eq_iff]
  simp only [left_eq, right_eq, Subgroup.mem_inf]
  exact or_iff_left (fun he ↦ by cases he.1)

/-- The action on unoriented edges is left multiplication on the labels. -/
theorem map_edge (g h : G) :
    Sym2.map (fun x ↦ h • x) (edge A B g) = edge A B (h * g) := rfl

/-- Pointwise and setwise stabilisers agree because no edge can be inverted. -/
theorem fixes_edge_iff (g h : G) :
    edge A B (h * g) = edge A B g ↔ g⁻¹ * h * g ∈ A ⊓ B := by
  rw [eq_comm, edge_eq, mul_assoc]

/-- All edges are obtained by translating the base edge. -/
theorem exists_edge {e : Sym2 (Vertex A B)} (he : e ∈ (graph A B).edgeSet) :
    ∃ g, edge A B g = e := by
  obtain ⟨x, y⟩ := e
  obtain ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := he
  · exact ⟨g, rfl⟩
  · exact ⟨g, Sym2.eq_swap⟩

/-- Induction by appending elements of either generating subgroup. -/
theorem factor_induction (ht : A ⊔ B = ⊤) {P : G → Prop} (one : P 1)
    (step : ∀ g a, a ∈ A ∨ a ∈ B → P g → P (g * a)) (g : G) : P g := by
  have hg : g ∈ Subgroup.closure ((A : Set G) ∪ B) := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq, ht]
    exact Subgroup.mem_top _
  exact Subgroup.closure_induction_right (p := fun x _ ↦ P x) one
    (fun x _ y h ↦ step x y h)
    (fun x _ y h ↦ step x y⁻¹ (Or.imp A.inv_mem B.inv_mem h)) hg

theorem connected (ht : A ⊔ B = ⊤) : (graph A B).Connected := by
  have reach (g : G) : (graph A B).Reachable (left A B 1) (left A B g) := by
    refine factor_induction A B ht
      (P := fun x ↦ (graph A B).Reachable (left A B 1) (left A B x))
      (.refl _) ?_ g
    intro x a ha h
    rcases ha with ha | ha
    · rwa [← (left_eq A B x (x * a)).mpr (by simpa using ha)]
    · have e := (right_eq A B x (x * a)).mpr (by simpa using ha)
      exact (h.trans (adj A B x).reachable).trans (e.symm ▸ (adj A B (x * a)).symm.reachable)
  have hall (x : Vertex A B) : (graph A B).Reachable (left A B 1) x := by
    obtain ⟨g, rfl | rfl⟩ := vertex_cases A B x
    · simpa using reach g
    · simpa using (reach g).trans (adj A B g).reachable
  exact ⟨fun x y ↦ (hall x).symm.trans (hall y)⟩

end BassSerre
