/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.BallEscape
public import GGT.Metric.DualGates

/-!
# From wall choices to components outside balls

**Sources.** Genevois, [proof of Proposition A.2](https://arxiv.org/pdf/1610.07791#page=54),
uses the infinitely many walls separating a nonprincipal choice from a basepoint.
Krön, [proof of Theorem 5](https://arxiv.org/pdf/math/0010033#page=11),
uses nested components outside balls. We use finite sectors to pass directly
from the choice to such components, without enumerating the walls.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph.WallDual.Boundary

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {o : V}
    (b : Boundary W)

theorem infinite_diff (h : D.IsWallMap W) (g : D.IsMedianGraph) (o : V) :
    (b.val ∆ W o).Infinite := by
  intro hf
  obtain ⟨x, hx⟩ := principal_surjective h g o ⟨_, b.property.1, hf⟩
  exact b.property.2 ⟨x, congrArg Subtype.val hx⟩

theorem sector_outside (h : D.IsWallMap W) (g : D.IsMedianGraph) (o : V) (n : ℕ) :
    ∃ F : Finset ι, F.card = n + 1 ∧ ∀ x ∈ b.sector F, n < D.dist x o := by
  obtain ⟨F, hf, hc⟩ := (b.infinite_diff h g o).exists_subset_card_eq (n + 1)
  refine ⟨F, hc, fun x hx ↦ ?_⟩
  have hs : (F : Set ι) ⊆ W x ∆ W o := by
    intro i hi
    have hd := hf hi
    have he : i ∈ W x ↔ i ∈ b.val := hx i hi
    simp only [mem_symmDiff] at hd ⊢
    tauto
  obtain ⟨ha, hd⟩ := h.count (g.connected x o)
  have hi := ncard_le_ncard hs ha
  rw [ncard_coe_finset, hc, hd] at hi
  exact Nat.lt_of_succ_le hi

def TendsToBall (a : D.BallEnd o) : Prop :=
  ∀ n, ∃ F, b.sector F ⊆ (a.part n).supp

theorem exists_ballEnd (h : D.IsWallMap W) (g : D.IsMedianGraph) (o : V) :
    ∃ a : D.BallEnd o, b.TendsToBall a := by
  have aux (n : ℕ) : ∃ C : D.ComponentCompl {x | D.dist x o ≤ n},
      ∃ F, b.sector F ⊆ C.supp := by
    obtain ⟨F, _, hf⟩ := b.sector_outside h g o n
    obtain ⟨x, hx⟩ := b.sector_nonempty h g F
    have ho : x ∉ {z | D.dist z o ≤ n} := not_le.mpr (hf x hx)
    refine ⟨D.componentComplMk ho, F, fun y hy ↦ ?_⟩
    by_contra hn
    obtain ⟨p, hp⟩ := g.connected.exists_walk_length_eq_dist y x
    obtain ⟨z, hz, hk⟩ := p.meets_cut hn (D.componentComplMk_mem ho)
    exact (hf z (b.sector_convex h g.connected F y hy x hx
      (g.connected.mem_vertexInterval_of_shortest hp hz))).not_ge hk
  choose C F hf using aux
  refine ⟨⟨C, ?_⟩, fun n ↦ ⟨F n, hf n⟩⟩
  intro i j hij
  have hs : {z | D.dist z o ≤ i} ⊆ {z | D.dist z o ≤ j} :=
    fun _ hz ↦ le_trans hz hij
  obtain ⟨x, hx, hy⟩ := b.sectors_meet h g (F j) (F i)
  exact (ComponentCompl.hom_eq_iff_le _ hs _).mp
    ((ComponentCompl.hom_eq_iff_not_disjoint _ hs _).mpr
      (Set.not_disjoint_iff.mpr ⟨x, hf _ hx, hf _ hy⟩))

noncomputable def toBallEnd (h : D.IsWallMap W) (g : D.IsMedianGraph) (o : V) :
    D.BallEnd o := (b.exists_ballEnd h g o).choose

theorem tendsToBall (h : D.IsWallMap W) (g : D.IsMedianGraph) (o : V) :
    b.TendsToBall (b.toBallEnd h g o) := (b.exists_ballEnd h g o).choose_spec

theorem toBallEnd_eq (h : D.IsWallMap W) (g : D.IsMedianGraph)
    {a : D.BallEnd o} (ha : b.TendsToBall a) : b.toBallEnd h g o = a := by
  apply BallEnd.ext
  funext n
  obtain ⟨F, hf⟩ := b.tendsToBall h g o n
  obtain ⟨G, hg⟩ := ha n
  obtain ⟨x, hx, hy⟩ := b.sectors_meet h g F G
  exact (hf hx).choose_spec.symm.trans (hg hy).choose_spec

theorem toEnd_toBallEnd (h : D.IsWallMap W) (g : D.IsMedianGraph) (o : V) :
    (b.toBallEnd h g o).toEnd = b.toEnd h g := by
  symm
  apply b.toEnd_eq h g
  intro K
  obtain ⟨n, hn⟩ := (b.toBallEnd h g o).liesOver_toEnd K
  obtain ⟨F, hf⟩ := b.tendsToBall h g o n
  exact ⟨F, hf.trans hn⟩

theorem exists_toBallEnd (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (a : D.BallEnd o) (hu : ∀ v, ¬ DominatesEnd v a.toEnd) :
    ∃ b : Boundary W, b.toBallEnd h g o = a := by
  have ha : ApproachesEnd univ a.toEnd := by
    intro K
    obtain ⟨x, hx⟩ := (a.toEnd.val (Opposite.op K)).nonempty
    exact ⟨x, mem_univ _, hx⟩
  obtain ⟨b, he, _⟩ := (undominated_iff h g a.toEnd).mp hu _ ha
  have hi := BallEnd.unique_of_escapesBalls
    ((g.connected.escapesBalls_iff_undominated o a.toEnd).mpr hu)
  exact ⟨b, hi.unique ((b.toEnd_toBallEnd h g o).trans he) rfl⟩

end SimpleGraph.WallDual.Boundary
