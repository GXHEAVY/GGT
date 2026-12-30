/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Cantor
public import GGT.Tree.EdgeSide
public import GGT.Tree.Expansion

/-!
# Ends of trees branching outside a finite set

**Sources.** Druţu and Kapovich,
[Exercise 9.21, pp. 294–295](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=314).
Compare Mosher, Sageev and Whyte,
[§3.1, p. 129](https://annals.math.princeton.edu/wp-content/uploads/annals-v158-n1-p02.pdf#page=15)
for bounded-valence bushy trees. We use finite vertex cuts, explicit infinitude
and a lower bound of three on all but finitely many degrees.
-/

public section

open Opposite Set
open scoped SimpleGraph.EndTopology

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V}

/-- If every vertex outside a cut has two neighbours of greater height outside
that cut, removing one further vertex leaves only infinite components. -/
theorem ComponentCompl.infinite_of_two_higher {B : Set V} {x : V} (height : V → ℕ)
    (h : ∀ v ∉ B, ∃ y z, y ≠ z ∧ D.Adj v y ∧ D.Adj v z ∧
      y ∉ B ∧ z ∉ B ∧ height v < height y ∧ height v < height z)
    (C : D.ComponentCompl (insert x B)) : C.supp.Infinite := by
  classical
  intro hf
  have hn : hf.toFinset.Nonempty := by
    obtain ⟨v, hv⟩ := C.nonempty
    exact ⟨v, hf.mem_toFinset.mpr hv⟩
  obtain ⟨v, hv, hm⟩ := hf.toFinset.exists_max_image height hn
  have hc : v ∈ C := hf.mem_toFinset.mp hv
  obtain ⟨y, z, hyz, hy, hz, hyB, hzB, hyl, hzl⟩ :=
    h v (fun e ↦ notMem_of_mem hc (Or.inr e))
  have eq (w : V) (ha : D.Adj v w) (hw : w ∉ B) (hl : height v < height w) : w = x := by
    by_contra he
    have hC := mem_of_adj v w hc (show w ∉ insert x B by simp [he, hw]) ha
    exact hl.not_ge (hm w (hf.mem_toFinset.mpr hC))
  exact hyz ((eq y hy hyB hyl).trans (eq z hz hzB hzl).symm)

namespace IsTree

variable (t : D.IsTree)

include t

/-- Two different neighbours of a removed vertex cannot share a component. -/
theorem eq_of_adj_mem_component {K : Set V} {x y z : V} {C : D.ComponentCompl K}
    (hx : x ∈ K) (hy : D.Adj x y) (hz : D.Adj x z) (hyC : y ∈ C) (hzC : z ∈ C) :
    y = z := by
  have he : (y ∈ D.edgeSide x y) = (z ∈ D.edgeSide x y) := by
    refine ComponentCompl.eq_of_mem (fun v ↦ v ∈ D.edgeSide x y) ?_ hyC hzC
    intro u v hu hv a
    apply propext
    constructor
    · intro h
      by_contra hn
      exact hv ((t.crossing_edgeSide hy a.symm hn h).1.symm ▸ hx)
    · intro h
      by_contra hn
      exact hu ((t.crossing_edgeSide hy a hn h).1.symm ▸ hx)
  have h₁ : y ∈ D.edgeSide x y := by
    simp [edgeSide, dist_eq_one_iff_adj.mpr hy.symm]
  have h₂ : z ∈ D.edgeSide x z := by
    simp [edgeSide, dist_eq_one_iff_adj.mpr hz.symm]
  by_contra h
  exact Set.disjoint_left.mp (t.disjoint_edgeSide hy hz h) (he.mp h₁) h₂

/-- Counting branches at a vertex, including those that may be finite. -/
theorem card_componentCompl_singleton (x : V) :
    Nat.card (D.ComponentCompl {x}) = (D.neighborSet x).ncard := by
  have outside (y : D.neighborSet x) : y.val ∉ ({x} : Set V) :=
    (show D.Adj x y.val from y.property).ne.symm
  let f (y : D.neighborSet x) := D.componentComplMk (outside y)
  have mem (y : D.neighborSet x) : y.val ∈ f y := D.componentComplMk_mem (outside y)
  have inj : Function.Injective f := by
    intro y z he
    apply Subtype.ext
    exact t.eq_of_adj_mem_component (Set.mem_singleton x) y.property z.property
      (mem y) (he.symm ▸ mem z)
  have sur : Function.Surjective f := by
    intro C
    obtain ⟨⟨y, z⟩, hy, hz, h⟩ :=
      ComponentCompl.exists_adj_boundary_pair t.connected.preconnected (Set.singleton_nonempty x) C
    change z = x at hz
    change D.Adj y z at h
    subst z
    exact ⟨⟨y, h.symm⟩, hy.choose_spec⟩
  rw [Set.ncard_def]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩)).symm

variable [D.LocallyFinite]

/-- Outside a large enough ball every vertex has two neighbours farther out. -/
private theorem branching_cut (o : V) (F K : Finset V)
    (h : ∀ v ∉ F, 3 ≤ (D.neighborSet v).ncard) :
    ∃ B : Finset V, K ⊆ B ∧ ∀ v ∉ B, ∃ y z, y ≠ z ∧ D.Adj v y ∧ D.Adj v z ∧
      y ∉ B ∧ z ∉ B ∧ D.dist o v < D.dist o y ∧ D.dist o v < D.dist o z := by
  classical
  let R := (K ∪ F).sup (D.dist o)
  let B := (t.connected.finite_closedBall o R).toFinset
  have mem (v : V) : v ∈ B ↔ D.dist o v ≤ R := by simp [B, dist_comm (u := v)]
  have sub : K ∪ F ⊆ B := fun v hv ↦ (mem v).mpr (Finset.le_sup (f := D.dist o) hv)
  refine ⟨B, Finset.subset_union_left.trans sub, fun v hv ↦ ?_⟩
  have hd := h v (fun he ↦ hv (sub (Finset.mem_union_right K he)))
  have ho := t.ncard_le_outwardNeighbors_add_one o v (Set.toFinite _)
  have hb : 1 < (D.outwardNeighbors o v).ncard := by omega
  obtain ⟨y, z, ⟨hy, dy⟩, ⟨hz, dz⟩, hne⟩ :=
    (one_lt_ncard_iff (finite_of_ncard_pos (Nat.zero_lt_of_lt hb))).mp hb
  have far (w : V) (hw : D.dist o v < D.dist o w) : w ∉ B :=
    fun e ↦ hv ((mem v).mpr (hw.le.trans ((mem w).mp e)))
  exact ⟨y, z, hne, hy, hz, far y dy, far z dz, dy, dz⟩

/-- Every prescribed finite cut leaves room to separate two ends in any chosen direction. -/
theorem perfect_ends_of_cofinite_degree (F : Finset V)
    (h : ∀ v ∉ F, 3 ≤ (D.neighborSet v).ncard) : PerfectSpace D.end := by
  classical
  refine ⟨preperfect_iff_nhds.mpr fun e _ U hu ↦ ?_⟩
  obtain ⟨K, hk⟩ := mem_nhds_end_iff.mp hu
  obtain ⟨o⟩ := t.connected.nonempty
  obtain ⟨B, hB, hb⟩ := t.branching_cut o F K h
  obtain ⟨x, hx⟩ := (e.val (op B)).nonempty
  obtain ⟨y, z, hyz, hy, hz, hyB, hzB, _, _⟩ := hb x hx.choose
  let L := insert x B
  have build (w : V) (ha : D.Adj x w) (hw : w ∉ B) :
      ∃ d : D.end, d ∈ U ∧ w ∈ (d.val (op L)).supp := by
    have hwL : w ∉ (L : Set V) := by simp [L, ha.ne.symm, hw]
    let C := D.componentComplMk hwL
    have hi : C.supp.Infinite := by
      have hl : (L : Set V) = insert x (B : Set V) := Finset.coe_insert _ _
      have hall : ∀ A : D.ComponentCompl (L : Set V), A.supp.Infinite := by
        rw [hl]
        intro A
        exact ComponentCompl.infinite_of_two_higher (D.dist o) hb A
      exact hall C
    obtain ⟨d, hd⟩ := t.connected.exists_end_of_infinite_component (K := L) hi
    have hdw : w ∈ (d.val (op L)).supp := hd.symm ▸ D.componentComplMk_mem hwL
    have hdB := end_subset d (Finset.subset_insert x B) hdw
    have heB := ComponentCompl.mem_of_adj x w hx hw ha
    exact ⟨d, hk (end_eq_of_subset (e := d) (d := e) hB
      (hdB.choose_spec.symm.trans heB.choose_spec)), hdw⟩
  obtain ⟨a, ha, hay⟩ := build y hy hyB
  obtain ⟨b, hb', hbz⟩ := build z hz hzB
  by_cases he : a = e
  · refine ⟨b, ⟨hb', mem_univ _⟩, fun hbe ↦ hyz ?_⟩
    rw [he] at hay
    rw [hbe] at hbz
    exact t.eq_of_adj_mem_component (Finset.mem_insert_self x B) hy hz hay hbz
  · exact ⟨a, ⟨ha, mem_univ _⟩, he⟩

/-- Finite exceptions and variable degrees are allowed. -/
theorem cantor_ends_of_cofinite_degree [Infinite V] (F : Finset V)
    (h : ∀ v ∉ F, 3 ≤ (D.neighborSet v).ncard) :
    Nonempty (D.end ≃ₜ (ℕ → Bool)) := by
  have := t.connected.exists_end
  have := t.perfect_ends_of_cofinite_degree F h
  exact t.connected.cantor_ends_of_perfect

end IsTree
end SimpleGraph
