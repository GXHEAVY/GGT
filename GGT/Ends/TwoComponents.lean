/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.Translate
public import GGT.Ends.InfiniteComponents

/-!
# Nested components in a two-ended graph

**Source.** Behrstock, *Geometric Group Theory: An Introduction*,
[Theorem 4.9](https://people.math.osu.edu/davis.12/courses/8800/Behrstock.pdf#page=8) and
[Lemma 4.10](https://people.math.osu.edu/davis.12/courses/8800/Behrstock.pdf#page=9).
We move a separating cut into each of the two infinite components. Composing
the two moves if needed gives a strictly nested translate.
-/

public section

namespace SimpleGraph

open Set Opposite

variable {V : Type*} {D : SimpleGraph V} [D.LocallyFinite] (c : D.Connected)

include c

/-- In a two-ended graph the components chosen by the two ends cover all but
finitely many vertices, even when the two choices coincide. -/
theorem Connected.cofinite_pair_of_two_ends {a b : D.end}
    (hab : ∀ e : D.end, e = a ∨ e = b) (K : Finset V) :
    ((a.val (op K)).supp ∪ (b.val (op K)).supp)ᶜ.Finite := by
  classical
  have : Fact D.Preconnected := ⟨c.preconnected⟩
  let S := {U : D.ComponentCompl K | U ≠ a.val (op K) ∧ U ≠ b.val (op K)}
  have hf : (⋃ U ∈ S, U.supp).Finite := by
    apply (Set.toFinite S).biUnion
    intro U hU
    by_contra hi
    obtain ⟨e, rfl⟩ := c.exists_end_of_infinite_component hi
    rcases hab e with rfl | rfl
    · exact hU.1 rfl
    · exact hU.2 rfl
  refine (K.finite_toSet.union hf).subset fun x hx ↦ ?_
  by_cases hk : x ∈ (K : Set V)
  · exact .inl hk
  have hm := D.componentComplMk_mem hk
  exact .inr (Set.mem_iUnion₂.mpr ⟨D.componentComplMk hk,
    ⟨fun h ↦ hx (.inl (h ▸ hm)), fun h ↦ hx (.inr (h ▸ hm))⟩, hm⟩)

/-- Of two components of a separating cut, at least one translates strictly
inside any given infinite component. -/
theorem InvariantUnder.exists_nested_component {G : Type*} [Group G] [MulAction G V]
    [Finite (MulAction.orbitRel.Quotient G V)] (ha : D.InvariantUnder G)
    {K : Finset V} (hne : K.Nonempty) {A B C : D.ComponentCompl K}
    (hne' : A ≠ B) (hi : C.supp.Infinite) :
    ∃ (g : G) (U : D.ComponentCompl K), (U = A ∨ U = B) ∧
      (∀ x ∈ U, g • x ∈ C) ∧ ∃ y ∈ C, g⁻¹ • y ∉ U := by
  obtain ⟨g, L, F, he, hl, hk⟩ := ha.exists_deep_translate c hi K
  obtain ⟨s, hs⟩ := hne
  have aux (U : D.ComponentCompl K) (h : ∃ x ∈ U, g • x ∉ F) :
      (∀ x ∈ U, g • x ∈ C) ∧ ∃ y ∈ C, g⁻¹ • y ∉ U := by
    obtain ⟨T, ht⟩ := ha.exists_smul_component g (L := (L : Set V)) he U
    obtain ⟨x, hx, hfx⟩ := h
    have htf : T ≠ F := fun h ↦ hfx (h ▸ (ht x).mpr hx)
    have hsub := ComponentCompl.subset_of_cut_subset c ⟨g • s, (he _).mpr hs⟩ hl
      ((ComponentCompl.pairwise_disjoint htf).mono_right hk)
    refine ⟨fun y hy ↦ hsub ((ht _).mpr hy), g • s, hl ((he _).mpr hs), ?_⟩
    rw [inv_smul_smul]
    exact fun h ↦ h.choose hs
  by_cases h : ∃ x ∈ A, g • x ∉ F
  · exact ⟨g, A, .inl rfl, aux A h⟩
  refine ⟨g, B, .inr rfl, aux B ?_⟩
  obtain ⟨x, hx⟩ := A.nonempty
  obtain ⟨y, hy⟩ := B.nonempty
  have hx' : g • x ∈ F := by_contra fun ho ↦ h ⟨x, hx, ho⟩
  obtain ⟨T, ht⟩ := ha.exists_smul_component g (L := (L : Set V)) he A
  have heq := ((ht _).mpr hx).choose_spec.symm.trans hx'.choose_spec
  refine ⟨y, hy, fun hy' ↦ ?_⟩
  rw [← heq] at hy'
  exact Set.disjoint_left.mp (ComponentCompl.pairwise_disjoint hne') ((ht _).mp hy') hy

/-- Two distinct ends suffice to produce a strict translate of an end component. -/
theorem InvariantUnder.exists_nested_end {G : Type*} [Group G] [MulAction G V]
    [Finite (MulAction.orbitRel.Quotient G V)] (ha : D.InvariantUnder G)
    {a b : D.end} (hab : a ≠ b) :
    ∃ (K : Finset V) (g : G) (e d : D.end), e.val (op K) ≠ d.val (op K) ∧
      (∀ x ∈ (e.val (op K)).supp, g • x ∈ (e.val (op K)).supp) ∧
      ∃ y ∈ (e.val (op K)).supp, g⁻¹ • y ∉ (e.val (op K)).supp := by
  classical
  obtain ⟨S, hS⟩ := exists_disjoint_components hab
  obtain ⟨o⟩ := c.nonempty
  let K := insert o S
  have hd : a.val (op K) ≠ b.val (op K) := by
    obtain ⟨x, hx⟩ := (a.val (op K)).nonempty
    intro he
    have hs : S ⊆ K := Finset.subset_insert ..
    apply Set.disjoint_left.mp hS (end_subset a hs hx)
    rw [he] at hx
    exact end_subset b hs hx
  have hn : K.Nonempty := Finset.insert_nonempty ..
  obtain ⟨g, U, hU, hg, y, hy, hy'⟩ :=
    ha.exists_nested_component c hn hd (end_component_infinite a K)
  rcases hU with rfl | rfl
  · exact ⟨K, g, a, b, hd, hg, y, hy, hy'⟩
  obtain ⟨h, T, hT, hh, z, hz, hz'⟩ :=
    ha.exists_nested_component c hn hd.symm (end_component_infinite b K)
  rcases hT with rfl | rfl
  · exact ⟨K, h, b, a, hd.symm, hh, z, hz, hz'⟩
  refine ⟨K, g * h, a, b, hd, fun x hx ↦ ?_, y, hy, fun hm ↦ ?_⟩
  · rw [mul_smul]
    exact hg _ (hh _ hx)
  · rw [mul_inv_rev, mul_smul] at hm
    have := hh _ hm
    rw [smul_inv_smul] at this
    exact hy' this

/-- A nested translate of an end component has finite difference when there
are just two ends and the cut distinguishes them. -/
theorem InvariantUnder.finite_gap {G : Type*} [Group G] [MulAction G V]
    (ha : D.InvariantUnder G) {g : G} {K : Finset V} {e d : D.end}
    (hall : ∀ u : D.end, u = e ∨ u = d) (hd : e.val (op K) ≠ d.val (op K))
    (hs : ∀ x ∈ (e.val (op K)).supp, g • x ∈ (e.val (op K)).supp) :
    {x ∈ (e.val (op K)).supp | g⁻¹ • x ∉ (e.val (op K)).supp}.Finite := by
  classical
  let L := K.image (g • ·)
  have he : ∀ x, g • x ∈ (L : Set V) ↔ x ∈ (K : Set V) := by
    simp [L]
  obtain ⟨U, hu⟩ := ha.exists_smul_component g he (e.val (op K))
  have hi : U.supp.Infinite := by
    apply ((end_component_infinite e K).image (MulAction.toPerm g).injective.injOn).mono
    rintro _ ⟨x, hx, rfl⟩
    exact (hu x).mpr hx
  obtain ⟨f, hf⟩ := c.exists_end_of_infinite_component (K := L) hi
  have out (x : V) (hx : x ∈ (f.val (op L)).supp) : g⁻¹ • x ∈ (e.val (op K)).supp := by
    apply (hu _).mp
    rw [smul_inv_smul, ← hf]
    exact hx
  have hfe : f = e := by
    rcases hall f with h | h
    · exact h
    obtain ⟨x, hx, hx'⟩ := end_common_vertex f L K
    have hm := hs _ (out x hx)
    rw [smul_inv_smul] at hm
    rw [h] at hx'
    exact (Set.disjoint_left.mp (ComponentCompl.pairwise_disjoint hd) hm hx').elim
  subst f
  apply (c.cofinite_pair_of_two_ends hall (K ∪ L)).subset
  rintro x ⟨hx, ho⟩ (h | h)
  · exact ho (out x (end_subset e Finset.subset_union_right h))
  · exact Set.disjoint_left.mp (ComponentCompl.pairwise_disjoint hd) hx
      (end_subset d Finset.subset_union_left h)

end SimpleGraph
