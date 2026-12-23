/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Tree.Projection

/-!
# Lines in trees

**Source.** Figà-Talamanca and Nebbia, *Harmonic Analysis and Representation Theory
for Groups Acting on Homogeneous Trees*,
[Theorem 3.2](https://assets.cambridge.org/97805214/24448/excerpt/9780521424448_excerpt.pdf#page=7).
A sequence of adjacent vertices without immediate reversals gives a geodesic line.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {l : ℤ → V}

/-- An integer parametrisation by unit steps in both directions. -/
def IsGeodesicLine (D : SimpleGraph V) (l : ℤ → V) : Prop :=
  ∀ i : ℤ, ∀ n : ℕ, D.dist (l i) (l (i + n)) = n

theorem IsGeodesicLine.dist (h : D.IsGeodesicLine l) (i j : ℤ) :
    D.dist (l i) (l j) = (j - i).natAbs := by
  have aux (a b : ℤ) (hab : a ≤ b) : D.dist (l a) (l b) = (b - a).natAbs := by
    have e := h a (b - a).natAbs
    rwa [show a + ((b - a).natAbs : ℤ) = b by omega] at e
  rcases le_total i j with hij | hij
  · exact aux i j hij
  · rw [dist_comm, aux j i hij]
    omega

theorem IsGeodesicLine.injective (h : D.IsGeodesicLine l) : Function.Injective l := by
  intro i j he
  have e := h.dist i j
  rw [he, dist_self] at e
  omega

/-- In a connected graph of valence two, a geodesic line covers every vertex. -/
theorem IsGeodesicLine.surjective_of_degree_two (h : D.IsGeodesicLine l)
    (c : D.Connected) (hd : ∀ x, (D.neighborSet x).ncard = 2) : Function.Surjective l := by
  have step (i : ℤ) (y : V) (ha : D.Adj (l i) y) : y ∈ Set.range l := by
    have he : {l (i - 1), l (i + 1)} = D.neighborSet (l i) := by
      apply Set.eq_of_subset_of_ncard_le
      · intro x hx
        change D.Adj (l i) x
        rw [← dist_eq_one_iff_adj]
        rcases hx with rfl | hx
        · rw [h.dist]; omega
        · change x = l (i + 1) at hx
          rw [hx, h.dist]; omega
      · rw [hd, Set.ncard_pair (h.injective.ne (by omega))]
      · exact Set.finite_of_ncard_pos (by rw [hd]; decide)
    have hy : y ∈ D.neighborSet (l i) := ha
    rw [← he, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> exact Set.mem_range_self _
  have path {x y : V} (p : D.Walk x y) (hx : x ∈ Set.range l) : y ∈ Set.range l := by
    induction p with
    | nil => exact hx
    | cons ha _ ih =>
      obtain ⟨i, rfl⟩ := hx
      exact ih (step i _ ha)
  intro y
  obtain ⟨p⟩ := c (l 0) y
  exact path p (Set.mem_range_self 0)

/-- A walk moving outwards at the previous step can only move inwards by reversing it. -/
theorem IsTree.dist_of_no_backtracking (t : D.IsTree) (p : ℕ → V)
    (ha : ∀ i, D.Adj (p i) (p (i + 1))) (hb : ∀ i, p i ≠ p (i + 2)) (n : ℕ) :
    D.dist (p 0) (p n) = n := by
  suffices ∀ k, D.dist (p 0) (p k) = k ∧ D.dist (p 0) (p (k + 1)) = k + 1 from
    (this n).1
  intro k
  induction k with
  | zero => exact ⟨dist_self, dist_eq_one_iff_adj.mpr (ha 0)⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rcases t.dist_eq_dist_add_one_of_adj (p 0) (ha (k + 1)) with h | h
    · exact (hb k (t.parent_unique (p 0) (ha k).symm (ha (k + 1))
        (by omega) (by exact Nat.lt_of_succ_le h.ge))).elim
    · omega

theorem IsTree.isGeodesicLine (t : D.IsTree)
    (ha : ∀ i, D.Adj (l i) (l (i + 1))) (hb : ∀ i, l i ≠ l (i + 2)) :
    D.IsGeodesicLine l := by
  intro i n
  have h := t.dist_of_no_backtracking (fun k ↦ l (i + k))
    (fun k ↦ by simpa [add_assoc] using ha (i + k))
    (fun k ↦ by simpa [add_assoc] using hb (i + k)) n
  simpa using h

/-- In a tree the image of a full line is convex. -/
theorem IsGeodesicLine.convex (h : D.IsGeodesicLine l) (t : D.IsTree) :
    ∀ a ∈ Set.range l, ∀ b ∈ Set.range l, D.vertexInterval a b ⊆ Set.range l := by
  have aux (i : ℤ) (n : ℕ) :
      D.vertexInterval (l i) (l (i + n)) ⊆ Set.range l := by
    induction n with
    | zero =>
      intro x hx
      simp only [Nat.cast_zero, add_zero, t.connected.mem_vertexInterval,
        dist_self, Nat.add_eq_zero_iff, t.connected.dist_eq_zero_iff] at hx
      exact ⟨i, hx.1⟩
    | succ n ih =>
      intro x hx
      rcases t.vertexInterval_subset _ (l (i + n)) _ hx with hx | hx
      · exact ih hx
      rw [t.connected.mem_vertexInterval, h.dist (i + n)] at hx
      by_cases he : D.dist (l (i + n)) x = 0
      · exact ⟨_, t.connected.dist_eq_zero_iff.mp he⟩
      · exact ⟨_, (t.connected.dist_eq_zero_iff.mp
          (show D.dist x (l (i + ↑(n + 1))) = 0 by omega)).symm⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rcases le_total i j with e | e
  · simpa only [show i + ((j - i).toNat : ℤ) = j by omega] using aux i (j - i).toNat
  · rw [vertexInterval_comm]
    simpa only [show j + ((i - j).toNat : ℤ) = i by omega] using aux j (i - j).toNat

end SimpleGraph
