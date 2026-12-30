/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.ProductBoundary
public import GGT.Metric.Gates
import Mathlib.Tactic.Linarith

/-!
# Gromov sequences projected to a gated set

**Sources.** Cashen, [Definition 1.3.20](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=185),
gives the gate equation. Dey and Kapovich,
[Corollary 2.7](https://arxiv.org/pdf/2301.02354v3#page=11),
test accumulation in a quasiconvex limit set in a hyperbolic group.
We test a Gromov sequence in a graph with uniformly thin triangles.
-/

@[expose] public section

open Metric

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V} {o x y : V} {S : Set V} {p : V → V}
    {C : ℕ} {r : D.GromovSeq o}

/-- An ambient class admitting a representative entirely in the subset. -/
def GromovBoundary.Represented (b : D.GromovBoundary o) (S : Set V) : Prop :=
  ∃ t : D.GromovSeq o, GromovBoundary.mk t = b ∧ ∀ n, t.val n ∈ S

namespace IsGate

variable (c : D.Connected) (hp : ∀ z, D.IsGate S z (p z))

include c hp

theorem product_le (hy : y ∈ S) :
    let := c.vertexMetric
    gromovProduct o x y ≤ Dist.dist o (p x) := by
  let := c.vertexMetric
  exact gromovProduct_le_dist_of_between o (c.dist_add_of_mem_interval ((hp x).2 y hy))

theorem dist_le_product (o x : V) :
    let := c.vertexMetric
    Dist.dist o (p x) ≤ gromovProduct o x (p x) + Dist.dist o (p o) := by
  let := c.vertexMetric
  have he := c.dist_add_of_mem_interval ((hp x).2 _ (hp o).1)
  dsimp only at he ⊢
  rw [gromovProduct_eq]
  linarith only [he, _root_.dist_triangle x o (p o), _root_.dist_triangle o (p o) (p x),
    _root_.dist_comm x o, _root_.dist_comm (p x) (p o)]

/-- The gate identity controls mixed products even outside the hyperbolic case. -/
theorem shares_iff_projected {u : ℕ → V} :
    D.SharesProducts o u (p ∘ u) ↔ D.IsGromovSequence o (p ∘ u) := by
  have bound (x : V) :
      D.dist o x ≤ D.dist x (p x) + D.dist o (p x) ∧
      D.dist x (p x) + D.dist o (p x) ≤ D.dist o x + 2 * D.dist o (p o) := by
    have he := (hp x).dist_add c (hp o).1
    have h₁ := c.dist_triangle (u := o) (v := p x) (w := x)
    have h₂ := c.dist_triangle (u := x) (v := o) (w := p o)
    have h₃ := c.dist_triangle (u := o) (v := p o) (w := p x)
    rw [dist_comm (u := p x) (v := x)] at h₁
    rw [dist_comm (u := x) (v := o)] at h₂
    rw [dist_comm (u := p o) (v := p x)] at h₃
    omega
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := h k
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have he := (hp (u i)).dist_add c (hp (u j)).1
    have hu := hN i hi j hj
    simp only [Function.comp_apply] at hu ⊢
    have := bound (u i)
    omega
  · intro h k
    obtain ⟨N, hN⟩ := h (k + D.dist o (p o))
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have he := (hp (u i)).dist_add c (hp (u j)).1
    have hu := hN i hi j hj
    simp only [Function.comp_apply] at hu ⊢
    have := bound (u i)
    omega

variable (ht : D.HasThinTriangles C)
include ht

/-- A large product with any point in the subset forces a large product
with the gate, up to the distance from the basepoint to the subset. -/
theorem shares_of_represented (hr : (GromovBoundary.mk r).Represented S) :
    D.SharesProducts o r.val (p ∘ r.val) := by
  obtain ⟨s, hs, ha⟩ := hr
  let := c.vertexMetric
  let δ : ℝ := 3 * (C : ℝ) + 1
  have hb : HasGromovProductBound V δ := c.bound_of_hasThinTriangles ht
  have he := (GromovBoundary.exact_iff c ht).mp hs.symm
  rw [c.sharesProducts_iff] at he ⊢
  intro A
  obtain ⟨N, hN⟩ := he (A + δ + Dist.dist o (p o))
  obtain ⟨K, hK⟩ := (c.sharesProducts_iff.mp r.property) (A + δ)
  refine ⟨max N K, fun i hi j hj ↦ ?_⟩
  have hu := (hN j ((le_max_left _ _).trans hj) N le_rfl).trans_le
    (product_le c hp (ha N))
  have hv := dist_le_product c hp o (r.val j)
  have hw : A + δ < gromovProduct o (r.val j) (p (r.val j)) := by linarith only [hu, hv]
  exact lt_of_lt_of_le (lt_sub_iff_add_lt.mpr
    (lt_min (hK i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)) hw))
    (hb o (r.val i) (r.val j) (p (r.val j)))

theorem represented_iff_unbounded :
    (GromovBoundary.mk r).Represented S ↔ ∀ k : ℕ, ∃ i, k < D.dist o (p (r.val i)) := by
  constructor
  · intro hr k
    obtain ⟨N, hN⟩ := shares_of_represented c hp ht hr k
    refine ⟨N, ?_⟩
    have he := hN N le_rfl N le_rfl
    simp only [Function.comp_apply] at he
    have hu := c.dist_triangle (u := o) (v := p (r.val N)) (w := r.val N)
    rw [dist_comm (u := p (r.val N))] at hu
    omega
  intro hu
  have late (n : ℕ) : ∃ j, n ≤ j ∧ n < D.dist o (p (r.val j)) := by
    let a (i : ℕ) := D.dist o (p (r.val i))
    obtain ⟨j, hj⟩ := hu (max n ((Finset.range n).sup a))
    refine ⟨j, ?_, (lt_of_le_of_lt (le_max_left _ _) hj)⟩
    by_contra! h
    exact hj.not_ge ((Finset.le_sup (f := a) (Finset.mem_range.mpr h)).trans (le_max_right _ _))
  choose f hf he using late
  let t := fun j ↦ p (r.val (f j))
  have hm : D.SharesProducts o r.val t := by
    let := c.vertexMetric
    let δ : ℝ := 3 * (C : ℝ) + 1
    have hb : HasGromovProductBound V δ := c.bound_of_hasThinTriangles ht
    rw [c.sharesProducts_iff]
    intro A
    obtain ⟨N, hN⟩ := (c.sharesProducts_iff.mp r.property) (A + δ)
    obtain ⟨K, hK⟩ := exists_nat_gt (A + δ + Dist.dist o (p o))
    refine ⟨max N K, fun i hi j hj ↦ ?_⟩
    have hl : K < D.dist o (t j) := lt_of_le_of_lt ((le_max_right _ _).trans hj) (he j)
    have h₁ : (K : ℝ) < Dist.dist o (t j) := Nat.cast_lt.mpr hl
    have h₂ : Dist.dist o (t j) ≤ gromovProduct o (r.val (f j)) (t j) + Dist.dist o (p o) :=
      dist_le_product c hp o _
    have hw : A + δ < gromovProduct o (r.val (f j)) (t j) := by linarith only [hK, h₁, h₂]
    have h₃ := hN i ((le_max_left _ _).trans hi) _ (((le_max_left _ _).trans hj).trans (hf j))
    exact lt_of_lt_of_le (lt_sub_iff_add_lt.mpr (lt_min h₃ hw))
      (hb o (r.val i) (r.val (f j)) (t j))
  exact ⟨⟨t, hm.symm.trans hm c ht⟩, GromovBoundary.sound hm.symm, fun _ ↦ (hp _).1⟩

theorem projected_iff :
    D.IsGromovSequence o (p ∘ r.val) ↔ (GromovBoundary.mk r).Represented S := by
  refine ⟨fun h ↦ (represented_iff_unbounded c hp ht).mpr fun k ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h k
    have := hN N le_rfl N le_rfl
    simp only [Function.comp_apply, dist_self] at this
    exact ⟨N, by omega⟩
  · exact (shares_iff_projected c hp).mp (shares_of_represented c hp ht h)

end IsGate
end SimpleGraph
