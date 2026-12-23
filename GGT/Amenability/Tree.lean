/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Amenability.InvariantProbability
public import GGT.Tree.EdgeSide

/-!
# An obstruction to invariant probabilities on a tree

**Sources.** Tim Riley,
[page 4](https://pi.math.cornell.edu/~riley/Talks/What_is_amenability.pdf#page=4),
uses disjoint first-letter sets in a free group. We replace those sets by
the two sides of an edge in a tree, for application to the HNN tree of
[*Groups acting on trees*, Theorem 4.10](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf).
-/

@[expose] public section

open Set MulAction
open scoped Pointwise ENNReal

/-- Three disjoint translates of a set and two of its complement contradict
finite additivity of an invariant probability. -/
theorem MulAction.HasInvariantProbability.no_three_two {G X : Type*} [Group G] [MulAction G X]
    (h : HasInvariantProbability G X) (S : Set X) (a b c : G)
    (ha : Disjoint S (a • S)) (hb : Disjoint S (b • S))
    (hab : Disjoint (a • S) (b • S)) (hc : Disjoint Sᶜ (c • Sᶜ)) : False := by
  obtain ⟨m, h1, hadd, hi⟩ := h
  have bound (s : Set X) : m s ≤ 1 := by
    have he := hadd s sᶜ disjoint_compl_right
    rw [union_compl_self, h1] at he
    exact le_self_add.trans_eq he.symm
  have h₃ := (hadd _ _ (Disjoint.union_left hb hab)).symm.trans_le (bound _)
  have h₂ := (hadd _ _ hc).symm.trans_le (bound _)
  rw [hadd _ _ ha, hi, hi] at h₃
  rw [hi] at h₂
  have he := hadd S Sᶜ disjoint_compl_right
  rw [union_compl_self, h1] at he
  have hp : 1 + 1 + m S ≤ 1 + 1 + (0 : ℝ≥0∞) := by
    rw [add_zero]
    refine le_trans (le_of_eq ?_) (add_le_add h₃ h₂)
    rw [he]
    ac_rfl
  have hz := (ENNReal.add_le_add_iff_left (by simp : (1 : ℝ≥0∞) + 1 ≠ ⊤)).mp hp
  rw [nonpos_iff_eq_zero.mp hz, zero_add] at he
  rw [← he, one_add_one_eq_two] at h₂
  exact ENNReal.one_lt_two.not_ge h₂

namespace SimpleGraph

variable {V G : Type*} [Group G] [MulAction G V] {D : SimpleGraph V} {x y z : V}

/-- Two moves through x, using four different incident edges, preclude an
invariant probability. Each pair of branches would have total mass one. -/
theorem IsTree.no_probability_of_four_branches (h : D.IsTree) (ha : D.InvariantUnder G)
    (x y z u v : V) (g k : G) (gy : g • x = y) (gz : g • z = x)
    (ku : k • x = u) (kv : k • v = x)
    (hy : D.Adj x y) (hz : D.Adj x z) (hu : D.Adj x u) (hv : D.Adj x v)
    (hyz : y ≠ z) (huv : u ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (hzu : z ≠ u) (hzv : z ≠ v) :
    ¬ HasInvariantProbability G V := by
  rintro ⟨m, h1, hadd, hinv⟩
  have full (a b : V) (r : G) (ra : r • x = a) (rb : r • b = x)
      (hxa : D.Adj x a) (hxb : D.Adj x b) (hne : a ≠ b) :
      m (D.edgeSide x a ∪ D.edgeSide x b) = 1 := by
    rw [hadd _ _ (h.disjoint_edgeSide hxa hxb hne), ← hinv r (D.edgeSide x b),
      ha.smul_edgeSide, ra, rb, ← h.compl_edgeSide hxa, ← hadd _ _ disjoint_compl_right,
      union_compl_self, h1]
  have hd : Disjoint (D.edgeSide x y ∪ D.edgeSide x z) (D.edgeSide x u ∪ D.edgeSide x v) :=
    Disjoint.union_left
      ((h.disjoint_edgeSide hy hu hyu).union_right (h.disjoint_edgeSide hy hv hyv))
      ((h.disjoint_edgeSide hz hu hzu).union_right (h.disjoint_edgeSide hz hv hzv))
  have bound (s : Set V) : m s ≤ 1 := by
    have he := hadd s sᶜ disjoint_compl_right
    rw [union_compl_self, h1] at he
    exact le_self_add.trans_eq he.symm
  have he := (hadd _ _ hd).symm.trans_le (bound _)
  rw [full y z g gy gz hy hz hyz, full u v k ku kv hu hv huv, one_add_one_eq_two] at he
  exact ENNReal.one_lt_two.not_ge he

end SimpleGraph
