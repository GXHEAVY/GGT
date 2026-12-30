/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module
public import GGT.Ends.GateFibres

/-!
# A single end under projection

**Sources.** Bürger and Kurkofka,
[Part I, §3, p. 538](https://doi.org/10.1002/jgt.22706),
characterise dispersed sets by absence of ends in their closure.
Fioravanti,
[proof of Lemma 4.17(2)](https://arxiv.org/pdf/1708.01005#page=30),
gives the projection rule. We compare individual fibres at one end,
allowing both dominated and undominated ends.
-/

@[expose] public section

open Set Opposite
open scoped symmDiff

namespace SimpleGraph

variable {V U ι : Type*} {D : SimpleGraph V} {E : SimpleGraph U}
  {s : Set V} {p : V → V} {W : V → Set ι} {e : D.end}

theorem MapsEnd.not_approaches_fibre {f : V → U} {d : E.end}
    (hm : MapsEnd f e d) (a : U) : ¬ ApproachesEnd {x | f x = a} e := by
  intro h
  obtain ⟨K, hk⟩ := hm {a}
  obtain ⟨x, hx, he⟩ := h K
  exact (hk he).choose (Finset.mem_singleton.mpr hx)

/-- Enlarge a cut past the fibres of the gates of its vertices. -/
theorem IsGate.mapsEnd_iff_fibres (c : D.Connected) (hp : ∀ x, D.IsGate s x (p x)) :
    MapsEnd p e e ↔ ∀ a, ¬ ApproachesEnd {x | p x = a} e := by
  classical
  refine ⟨fun hm ↦ hm.not_approaches_fibre, fun hf K ↦ ?_⟩
  have hn : ¬ ApproachesEnd (⋃ a ∈ p '' (K : Set V), {x | p x = a}) e := by
    rw [approachesEnd_iUnion_iff (K.finite_toSet.image p)]
    exact fun ⟨a, _, ha⟩ ↦ hf a ha
  unfold ApproachesEnd at hn
  push Not at hn
  obtain ⟨L, hl⟩ := hn
  refine ⟨K ∪ L, fun x hx ↦ ?_⟩
  have hk := end_subset e (show K ⊆ K ∪ L from Finset.subset_union_left) hx
  have ha := end_subset e (show L ⊆ K ∪ L from Finset.subset_union_right) hx
  by_contra h
  obtain ⟨q, hq⟩ := c.exists_walk_length_eq_dist (p x) x
  obtain ⟨y, hy, hm⟩ := q.meets_cut h hk
  have hxy := c.mem_vertexInterval_of_shortest hq hy
  have hv : y ∈ D.vertexInterval x (p x) := by
    rw [c.mem_vertexInterval, dist_comm (u := x) (v := y),
      dist_comm (u := y) (v := p x), dist_comm (u := x) (v := p x), add_comm]
    exact c.mem_vertexInterval.mp hxy
  have hg := (hp x).of_mem_interval c hv
  have he := (hp y).eq_of_nearest c hg.1 (hg.nearest c _ (hp y).1)
  exact hl x (mem_iUnion₂.mpr ⟨p x, ⟨y, hm, he⟩, rfl⟩) ha

namespace WallDual.Boundary

/-- A choice projects to a given vertex exactly when the corresponding
gate fibre meets every sector. -/
theorem gateRow_eq_iff_adherent (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (hp : ∀ x, D.IsGate s x (p x)) (b : Boundary W) (a : V) :
    gateRow W s b.val = W a ↔ b.Adherent {x | p x = a} := by
  classical
  constructor
  · intro he F
    have ha : a ∈ s := gateRow_eq_vertex h g ⟨_, (hp a).1⟩
      (g.connected.convex_of_gates fun x ↦ ⟨_, hp x⟩) b.property.1 he
    obtain ⟨x, hx⟩ := b.sector_nonempty h g F
    have hd := (h.count (g.connected x a)).1
    obtain ⟨z, hz, hz'⟩ := b.sectors_meet h g F hd.toFinset
    obtain ⟨m, hm, _⟩ := g.median x a z
    refine ⟨m, ?_, fun i hi ↦ (side_halfspace h g.connected b.val i).1
      z (hz i hi) x (hx i hi) hm.2.1⟩
    have hg : D.IsGate s m a := by
      refine ⟨ha, fun u hu ↦ (h.mem_vertexInterval_iff g.connected).mpr
        (Set.disjoint_left.mpr fun i hi hi' ↦ ?_)⟩
      have hg' : i ∈ W x ∆ W m → i ∉ W m ∆ W a :=
        fun hi ↦ Set.disjoint_left.mp ((h.mem_vertexInterval_iff g.connected).mp hm.1) hi
      have hg'' : i ∈ W z ∆ W m → i ∉ W m ∆ W a :=
        fun hi ↦ Set.disjoint_left.mp ((h.mem_vertexInterval_iff g.connected).mp hm.2.2) hi
      have hxa : i ∈ W x ∆ W a := by
        simp only [mem_symmDiff] at hg' hi ⊢
        tauto
      have hzv : i ∈ W z ↔ i ∈ b.val := hz' i (hd.mem_toFinset.mpr hxa)
      have hs := agree_gateRow W s b.val i
      rw [he] at hs
      have hkeep (hue : i ∈ W u ↔ i ∈ b.val) : i ∈ W a ↔ i ∈ b.val :=
        hs.mpr ⟨u, hu, hue⟩
      simp only [mem_symmDiff] at hg'' hi hi'
      tauto
    exact (hp m).eq_of_nearest g.connected ha (hg.nearest g.connected _ (hp m).1)
  · intro hb
    ext i
    obtain ⟨x, hx, hi⟩ := hb {i}
    change p x = a at hx
    rw [← hx, ← gateRow_vertex h g.connected (hp x)]
    exact gateRow_congr (Iff.symm (hi i (Finset.mem_singleton_self i)))

theorem nonprincipal_of_mapsEnd (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (hp : ∀ x, D.IsGate s x (p x)) (hm : MapsEnd p e e)
    (b : Boundary W) (he : b.toEnd h g = e) : gateRow W s b.val ∉ range W := by
  rintro ⟨a, ha⟩
  subst e
  exact hm.not_approaches_fibre a (((gateRow_eq_iff_adherent h g hp b a).mp ha.symm).meets h g)

theorem mapsEnd_iff_nonprincipal (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (hp : ∀ x, D.IsGate s x (p x)) (hu : ∀ v, ¬ DominatesEnd v e) :
    MapsEnd p e e ↔
      ∀ b : Boundary W, b.toEnd h g = e → gateRow W s b.val ∉ range W := by
  refine ⟨nonprincipal_of_mapsEnd h g hp, fun hb ↦ ?_⟩
  apply (IsGate.mapsEnd_iff_fibres g.connected hp).mpr
  intro a ha
  obtain ⟨b, he, ht⟩ := (undominated_iff h g e).mp hu _ ha
  exact hb b he ⟨a, ((gateRow_eq_iff_adherent h g hp b a).mpr ht).symm⟩

end WallDual.Boundary
end SimpleGraph
