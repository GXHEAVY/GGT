/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Tree.Automorphism
public import GGT.Tree.Hyperbolicity

/-!
# A fixed vertex from a bounded orbit

**Source.** *Groups acting on trees*,
[Exercise 4.14](https://faculty.bicmr.pku.edu.cn/~wyang/ggt/BassSerre.pdf).
On vertices the fixed point conclusion requires ruling out inversions.
We use the four-point inequality to show that all centres lie within one edge.
-/

public section

namespace SimpleGraph.IsTree

variable {V : Type*} {D : SimpleGraph V} {s : Set V} (t : D.IsTree)
include t

/-- The centres of a nonempty bounded vertex set are equal or adjacent. -/
theorem dist_le_one_of_centres (hs : s.Nonempty) {x y : V} {r : ℕ}
    (hx : ∀ v ∈ s, D.dist x v ≤ r) (hy : ∀ v ∈ s, D.dist y v ≤ r)
    (hmin : ∀ z k, (∀ v ∈ s, D.dist z v ≤ k) → r ≤ k) :
    D.dist x y ≤ 1 := by
  by_contra! h
  obtain ⟨p, hp, _⟩ := t.existsUnique_path x y
  have hne : D.Adj x p.snd := Walk.adj_snd (fun hn ↦ by
    rw [hn.eq, dist_self] at h
    omega)
  have hz := (t.mem_vertexInterval_iff hp).mpr (p.getVert_mem_support 1)
  change p.snd ∈ D.vertexInterval x y at hz
  rw [t.connected.mem_vertexInterval, dist_eq_one_iff_adj.mpr hne] at hz
  have better (v : V) (hv : v ∈ s) : D.dist p.snd v < r := by
    have he := t.four_point p.snd x v y
    rw [dist_comm (u := p.snd) (v := x), dist_comm (u := v) (v := y),
      dist_eq_one_iff_adj.mpr hne] at he
    have := hx v hv
    have := hy v hv
    omega
  have := hmin p.snd (r - 1) fun v hv ↦ Nat.le_sub_one_of_lt (better v hv)
  obtain ⟨v, hv⟩ := hs
  have := better v hv
  omega

/-- A single centre is fixed simultaneously by every inversion-free automorphism
preserving the bounded set. -/
theorem exists_fixed_of_bounded (hs : s.Nonempty)
    (hb : ∃ x r, ∀ v ∈ s, D.dist x v ≤ r) :
    ∃ x, ∀ g : D ≃g D, g '' s = s → ¬ InvertsEdge g → g x = x := by
  classical
  have hex : ∃ r, ∃ x, ∀ v ∈ s, D.dist x v ≤ r := by
    obtain ⟨x, r, h⟩ := hb
    exact ⟨r, x, h⟩
  obtain ⟨x, hx⟩ := Nat.find_spec hex
  have hmin : ∀ z k, (∀ v ∈ s, D.dist z v ≤ k) → Nat.find hex ≤ k :=
    fun z _ h ↦ Nat.find_min' hex ⟨z, h⟩
  refine ⟨x, fun g hg hi ↦ ?_⟩
  have maps (u : V) (hu : ∀ v ∈ s, D.dist u v ≤ Nat.find hex) :
      ∀ v ∈ s, D.dist (g u) v ≤ Nat.find hex := by
    intro v hv
    rw [← hg] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    rw [g.dist_eq]
    exact hu w hw
  have h₁ := t.dist_le_one_of_centres hs hx (maps x hx) hmin
  have h₂ := t.dist_le_one_of_centres hs hx (maps _ (maps x hx)) hmin
  by_contra he
  have hn : D.dist x (g x) ≠ 0 := fun h ↦ he (t.connected.dist_eq_zero_iff.mp h).symm
  have ha := dist_eq_one_iff_adj.mp (show D.dist x (g x) = 1 by omega)
  have := t.dist_ne_of_adj x (g.map_adj_iff.mpr ha)
  exact hi ⟨x, ha, (t.connected.dist_eq_zero_iff.mp (by omega)).symm⟩

end SimpleGraph.IsTree
