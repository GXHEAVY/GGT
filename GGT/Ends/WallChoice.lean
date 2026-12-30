/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.WallDual
public import GGT.Ends.UniformEscape

/-!
# An end from a consistent choice of sides

**Sources.** Chen, Poulin, Tao and Tserunyan,
[Corollary 2.21](https://arxiv.org/pdf/2308.13010v2#page=11)
gives finite Helly for convex sets. Compare [Definitions 2.56–2.57 and
Proposition 2.59](https://arxiv.org/pdf/2308.13010v2#page=18) for convex
orientations and end compactification. We use Mathlib's components outside
finite vertex sets. Constructing an end needs neither local finiteness nor
finite hyperplanes.
-/

@[expose] public section

open Set Opposite

namespace SimpleGraph

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι}

/-- Project a witness for the old family into the next set. Convexity of each
old set keeps the projection inside it. The diagonal pairs supply nonemptiness. -/
theorem IsMedianGraph.finite_helly (g : D.IsMedianGraph) {A : ι → Set V}
    (hc : ∀ i, D.IsIntervalConvex (A i)) (hp : ∀ i j, (A i ∩ A j).Nonempty)
    (F : Finset ι) : ∃ x, ∀ i ∈ F, x ∈ A i := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨x⟩ := g.connected.nonempty
    exact ⟨x, by simp⟩
  | @insert i F _ ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨a, ha, _⟩ := g.existsUnique_gate ((hp i i).mono inter_subset_left) (hc i) x
    refine ⟨a, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ha.1
    obtain ⟨y, hy, hy'⟩ := hp i j
    exact hc j x (hx j hj) y hy' (ha.2 y hy)

namespace WallDual

/-- A pairwise consistent choice that no vertex realizes. -/
def Boundary (W : V → Set ι) := {s : Set ι // Consistent W s ∧ s ∉ range W}

namespace Boundary

/-- The vertices agreeing with this choice on a given finite set of labels. -/
def sector (b : Boundary W) (F : Finset ι) : Set V :=
  {x | ∀ i ∈ F, x ∈ side W b.val i}

variable (b : Boundary W)

theorem sector_nonempty (h : D.IsWallMap W) (g : D.IsMedianGraph) (F : Finset ι) :
    (b.sector F).Nonempty :=
  g.finite_helly (fun i ↦ (side_halfspace h g.connected b.val i).1) b.property.1 F

theorem sector_convex (h : D.IsWallMap W) (c : D.Connected) (F : Finset ι) :
    D.IsIntervalConvex (b.sector F) := by
  intro x hx y hy z hz i hi
  exact (side_halfspace h c b.val i).1 x (hx i hi) y (hy i hi) hz

theorem sector_avoids (K : Finset V) : ∃ F, ∀ x ∈ b.sector F, x ∉ K := by
  classical
  have miss (x : V) : ∃ i, x ∉ side W b.val i := by
    by_contra! hx
    exact b.property.2 ⟨x, Set.ext hx⟩
  choose f hf using miss
  exact ⟨K.image f, fun x hx hxK ↦ hf x (hx _ (Finset.mem_image_of_mem _ hxK))⟩

theorem sectors_meet (h : D.IsWallMap W) (g : D.IsMedianGraph) (F G : Finset ι) :
    (b.sector F ∩ b.sector G).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := b.sector_nonempty h g (F ∪ G)
  exact ⟨x, fun i hi ↦ hx i (Finset.mem_union_left _ hi),
    fun i hi ↦ hx i (Finset.mem_union_right _ hi)⟩

/-- Every sufficiently precise finite restriction picks out the indicated component. -/
def TendsTo (e : D.end) : Prop :=
  ∀ K : Finset V, ∃ F, b.sector F ⊆ (e.val (op K)).supp

theorem exists_end (h : D.IsWallMap W) (g : D.IsMedianGraph) :
    ∃ e : D.end, b.TendsTo e := by
  have aux (K : Finset V) : ∃ C : D.ComponentCompl K, ∃ F, b.sector F ⊆ C.supp := by
    obtain ⟨F, hf⟩ := b.sector_avoids K
    obtain ⟨x, hx⟩ := b.sector_nonempty h g F
    refine ⟨D.componentComplMk (K := (K : Set V)) (hf x hx), F, ?_⟩
    intro y hy
    by_contra hn
    obtain ⟨p, hp⟩ := g.connected.exists_walk_length_eq_dist y x
    obtain ⟨z, hz, hk⟩ := p.meets_cut hn (D.componentComplMk_mem (hf x hx))
    exact hf z (b.sector_convex h g.connected F y hy x hx
      (g.connected.mem_vertexInterval_of_shortest hp hz)) hk
  choose C F hf using aux
  refine ⟨⟨fun K ↦ C K.unop, ?_⟩, fun K ↦ ⟨F K, hf K⟩⟩
  intro K L f
  obtain ⟨x, hx, hy⟩ := b.sectors_meet h g (F K.unop) (F L.unop)
  exact (ComponentCompl.hom_eq_iff_not_disjoint _ (CategoryTheory.le_of_op_hom f) _).mpr
    (Set.not_disjoint_iff.mpr ⟨x, hf _ hx, hf _ hy⟩)

noncomputable def toEnd (h : D.IsWallMap W) (g : D.IsMedianGraph) : D.end :=
  (b.exists_end h g).choose

theorem tendsTo_toEnd (h : D.IsWallMap W) (g : D.IsMedianGraph) : b.TendsTo (b.toEnd h g) :=
  (b.exists_end h g).choose_spec

theorem toEnd_eq (h : D.IsWallMap W) (g : D.IsMedianGraph) {e : D.end} (he : b.TendsTo e) :
    b.toEnd h g = e := by
  by_contra hn
  obtain ⟨K, hd⟩ := exists_disjoint_components hn
  obtain ⟨F, hf⟩ := b.tendsTo_toEnd h g K
  obtain ⟨G, hg⟩ := he K
  obtain ⟨x, hx, hy⟩ := b.sectors_meet h g F G
  exact Set.disjoint_left.mp hd (hf hx) (hg hy)

end Boundary
end WallDual
end SimpleGraph
