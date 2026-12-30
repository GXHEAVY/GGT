/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.GateEnd
public import GGT.Ends.Contraction
public import GGT.Ends.Surjection

/-!
# Finite gate fibres and ends

**Sources.** Bürger and Kurkofka,
[Part III, preprint Lemma 3.5](https://arxiv.org/pdf/2004.00592#page=12),
give the direction bijection. Compare Fioravanti,
[proof of Lemma 4.17](https://arxiv.org/pdf/1708.01005#page=30),
for the gate on the completion. We test finiteness of the fibres by
the action on graph ends and by whether boundary choices stay nonprincipal.
-/

@[expose] public section

open Set Filter Opposite

namespace SimpleGraph

variable {V U ι : Type*} {D : SimpleGraph V} {E : SimpleGraph U}
    {s : Set V} {p : V → V} {W : V → Set ι}

theorem Connected.end_adherent_of_infinite [D.LocallyFinite] (c : D.Connected)
    (hs : s.Infinite) : ∃ e : D.end, ∀ K : Finset V, ∃ x ∈ s, x ∈ (e.val (op K)).supp := by
  classical
  choose x hx ho using hs.exists_notMem_finset
  let U := Ultrafilter.of (atTop : Filter (Finset V))
  have he (K : Finset V) : ∀ᶠ L in U.toFilter, x L ∉ K := by
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop K] with L hL
    exact fun hh ↦ ho L (hL hh)
  obtain ⟨e, h⟩ := c.exists_end_of_escape U x he
  refine ⟨e, fun K ↦ ?_⟩
  obtain ⟨L, hl⟩ := (h K).exists
  exact ⟨x L, hx L, hl⟩

theorem Connected.finite_fibres_of_mapsEnd [D.LocallyFinite] (c : D.Connected)
    {f : V → U} (hf : ∀ e : D.end, ∃ d : E.end, MapsEnd f e d) (a : U) :
    {x | f x = a}.Finite := by
  by_contra hn
  obtain ⟨e, he⟩ := c.end_adherent_of_infinite hn
  obtain ⟨d, hd⟩ := hf e
  obtain ⟨K, hk⟩ := hd {a}
  obtain ⟨x, hx, ha⟩ := he K
  exact (hk ha).choose (Finset.mem_singleton.mpr hx)

namespace IsGate

variable (c : D.Connected) (hp : ∀ x, D.IsGate s x (p x))
include c hp

theorem fixed {y : V} (hy : y ∈ s) : p y = y :=
  (hp y).eq_of_nearest c hy (by simp)

/-- The target is the induced subgraph on the set of destinations. -/
theorem finite_contraction (hf : ∀ a, {x | p x = a}.Finite) :
    D.IsFiniteContraction (D.induce s) (fun x ↦ (⟨p x, (hp x).1⟩ : s)) := by
  let f : V → s := fun x ↦ ⟨p x, (hp x).1⟩
  have fix (a : s) : f a.val = a := Subtype.ext (fixed c hp a.property)
  refine ⟨fun a ↦ (hf a.val).subset fun x hx ↦ congrArg Subtype.val hx,
    fun a ↦ ?_, fun x y h ↦ ?_, fun a b h ↦ ⟨a.val, b.val, fix a, fix b, induce_adj.mp h⟩⟩
  · let A := {x | f x = a}
    let o : A := ⟨a.val, fix a⟩
    have path (x : A) : (D.induce A).Reachable x o := by
      obtain ⟨w, hw⟩ := c.exists_walk_length_eq_dist x.val a.val
      have hx : p x.val = a.val := congrArg Subtype.val x.property
      have hg : D.IsGate s x.val a.val := hx ▸ hp x.val
      have hs (y) (hy : y ∈ w.support) : y ∈ A := by
        have h := hg.of_mem_interval c (c.mem_vertexInterval_of_shortest hw hy)
        exact Subtype.ext ((hp y).eq_of_nearest c a.property (h.nearest c _ (hp y).1))
      exact (w.induce A hs).reachable
    exact { preconnected := fun x y ↦ (path x).trans (path y).symm, nonempty := ⟨o⟩ }
  · have hl := (hp x).dist_le (hp y) c
    rw [dist_eq_one_iff_adj.mpr h] at hl
    rcases Nat.eq_or_lt_of_le hl with he | he
    · exact Or.inl (induce_adj.mpr (dist_eq_one_iff_adj.mp he))
    · exact Or.inr (Subtype.ext (c.dist_eq_zero_iff.mp (show D.dist (p x) (p y) = 0 by omega)))

theorem mapsEnd_of_finite (hf : ∀ a, {x | p x = a}.Finite) (e : D.end) :
    MapsEnd p e e :=
  (finite_contraction c hp hf).maps_section (r := Subtype.val)
    (fun a ↦ Subtype.ext (fixed c hp a.property)) e

theorem mapsEnd_iff [D.LocallyFinite] :
    (∀ e : D.end, MapsEnd p e e) ↔ ∀ a, {x | p x = a}.Finite :=
  ⟨fun h ↦ c.finite_fibres_of_mapsEnd (E := D) fun e ↦ ⟨e, h e⟩,
   mapsEnd_of_finite c hp⟩

end IsGate

namespace WallDual.Boundary

theorem gateRow_notMem_iff [D.LocallyFinite] (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (hp : ∀ x, D.IsGate s x (p x)) :
    (∀ b : Boundary W, gateRow W s b.val ∉ range W) ↔ ∀ a, {x | p x = a}.Finite := by
  classical
  constructor
  · intro hb a
    by_contra hn
    obtain ⟨e, he⟩ := g.connected.end_adherent_of_infinite hn
    obtain ⟨b, _, ha⟩ := (exists_adherent_iff h g _ e).mpr he
    apply hb b
    refine ⟨a, ?_⟩
    ext i
    obtain ⟨x, hx, hi⟩ := ha {i}
    change p x = a at hx
    rw [← hx, ← gateRow_vertex h g.connected (hp x)]
    exact gateRow_congr (hi i (Finset.mem_singleton_self i))
  · rintro hf b ⟨a, ha⟩
    obtain ⟨F, hF⟩ := isolate h g.connected a
    obtain ⟨G, hG⟩ := b.sector_avoids (hf a).toFinset
    obtain ⟨x, hx, hy⟩ := b.sectors_meet h g F G
    apply hG x hy
    apply (hf a).mem_toFinset.mpr
    change p x = a
    refine hF _ fun i hi ↦ ?_
    rw [ha, ← gateRow_vertex h g.connected (hp x)]
    exact gateRow_congr (hx i hi)

end WallDual.Boundary
end SimpleGraph
