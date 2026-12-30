/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.GateWalls
public import GGT.Metric.DualDistance

/-!
# When the dual adds no vertices

**Sources.** [Nica, Corollary 4.10, p. 306](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=10)
recovers a discrete median algebra. [Cashen, proof of Proposition 1.3.36,
pp. 194–195](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf#page=194)
uses the graph of ultrafilters satisfying the descending chain condition.
We work in the finite-change component of any exact wall map and realize
a consistent single flip by taking a gate.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph.WallDual

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} {o : V}

/-- A consistent single flip from an original row is realized by the gate
to the newly requested side. -/
theorem principal_flip (h : D.IsWallMap W) (g : D.IsMedianGraph)
    {x : V} {s : Set ι} (hs : Consistent W s) {i : ι} (hd : W x ∆ s = {i}) :
    ∃ a, D.IsGate (side W s i) x a ∧ W a = s := by
  have hi : (side W s i).Nonempty := (hs i i).mono inter_subset_left
  obtain ⟨a, ha, _⟩ := g.existsUnique_gate hi (side_halfspace h g.connected s i).1 x
  refine ⟨a, ha, ?_⟩
  ext j
  by_cases he : j = i
  · subst j
    exact ha.1
  have hx : j ∈ W x ↔ j ∈ s := by
    have hn : j ∉ W x ∆ s := by rw [hd, mem_singleton_iff]; exact he
    rw [mem_symmDiff] at hn
    tauto
  obtain ⟨b, hb, hb'⟩ := hs i j
  have hp := (ha.agree_iff h g.connected j).mpr ⟨b, hb, hx.trans (Iff.symm hb')⟩
  exact hp.symm.trans hx

/-- The principal map reaches every vertex of the finite-change dual. -/
theorem principal_surjective (h : D.IsWallMap W) (g : D.IsMedianGraph) (o : V) :
    Function.Surjective (principal h g.connected o) := by
  intro a
  obtain ⟨p⟩ := connected h g.connected o a (principal h g.connected o o)
  suffices ∀ b, (graph W o).Walk a b → b ∈ range (principal h g.connected o) →
      a ∈ range (principal h g.connected o) from this _ p ⟨o, rfl⟩
  clear p
  intro b q
  induction q with
  | nil => exact id
  | @cons u v w e _ ih =>
    intro hb
    obtain ⟨x, hx⟩ := ih hb
    obtain ⟨i, hi⟩ := e.symm
    rw [← hx] at hi
    obtain ⟨y, _, hy⟩ := principal_flip h g u.property.1 hi
    exact ⟨y, Subtype.ext hy⟩

/-- Any connected graph with an exact wall map is median precisely when
every dual vertex is already principal. -/
theorem surjective_iff (h : D.IsWallMap W) (c : D.Connected) (o : V) :
    Function.Surjective (principal h c o) ↔ D.IsMedianGraph := by
  refine ⟨fun surj ↦ ?_, fun g ↦ principal_surjective h g o⟩
  have gc := connected h c o
  have hw : (graph W o).IsWallMap (fun a ↦ a.val) := gc.isWallMap_iff.mpr (dist_eq h c)
  apply (h.isMedianGraph_iff c).mpr
  intro x y z
  obtain ⟨m, hm⟩ := (hw.isMedianGraph_iff gc).mp (isMedianGraph h c o)
    (principal h c o x) (principal h c o y) (principal h c o z)
  obtain ⟨a, rfl⟩ := surj m
  exact ⟨a, hm⟩

/-- The isomorphism on vertices is the original principal map. -/
noncomputable def principalIso (h : D.IsWallMap W) (g : D.IsMedianGraph) (o : V) :
    D ≃g graph W o where
  toEquiv := Equiv.ofBijective (principal h g.connected o)
    ⟨fun _ _ he ↦ h.injective g.connected (congrArg Subtype.val he),
      principal_surjective h g o⟩
  map_rel_iff' := by
    intro x y
    change (graph W o).Adj (principal h g.connected o x) (principal h g.connected o y) ↔ _
    rw [← dist_eq_one_iff_adj, ← dist_eq_one_iff_adj, dist_principal]

end SimpleGraph.WallDual
