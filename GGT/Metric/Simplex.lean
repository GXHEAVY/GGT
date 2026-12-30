/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.FiniteSupportCube
public import GGT.Ends.WallChoice
public import GGT.Metric.DualDistance
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# The simplex graph on finite cliques

**Source.** Bandelt and van de Vel,
[§2.1 and Proposition 2.2, p. 444](https://onlinelibrary.wiley.com/doi/pdfdirect/10.1112/plms/s3-58.3.439#page=6),
use finite complete subgraphs, with the empty simplex included.
We take distinct adjacent vertices. We also identify nonprincipal
choices of the membership coordinates with infinite cliques.
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph.Simplex

variable {ι : Type*} (G : SimpleGraph ι)

abbrev Vertex := {x : Finset ι // G.IsClique (x : Set ι)}

def origin : Vertex G := ⟨∅, by simp⟩

def row (x : Vertex G) : Set ι := x.val

section
variable [DecidableEq ι]

def graph : SimpleGraph (Vertex G) where
  Adj x y := (x.val ∆ y.val).card = 1
  symm := ⟨fun {x y} h ↦ by rwa [symmDiff_comm]⟩
  loopless := ⟨by simp⟩

variable {G}

def forget (G : SimpleGraph ι) : graph G →g FiniteSupportCube.graph ι where
  toFun x := x.val
  map_rel' h := h

theorem walk (x y : Vertex G) :
    ∃ p : (graph G).Walk x y, p.length = (x.val ∆ y.val).card := by
  induction hn : (x.val ∆ y.val).card using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases he : x.val = y.val
    · have h : x = y := Subtype.ext he
      subst y
      exact ⟨.nil, by simp_all⟩
    have step (a b : Vertex G) (i : ι) (ha : i ∈ a.val) (hb : i ∉ b.val)
        (hd : (a.val ∆ b.val).card = n) :
        ∃ p : (graph G).Walk a b, p.length = n := by
      let w : Vertex G :=
        ⟨a.val.erase i, Set.Pairwise.mono (fun _ hi ↦ (Finset.mem_erase.mp hi).2) a.property⟩
      have hw : (graph G).Adj a w := by
        have h : a.val ∆ w.val = {i} := by
          ext j
          by_cases hj : j = i
          · subst j
            simp [w, Finset.mem_symmDiff, ha]
          · simp [w, Finset.mem_symmDiff, hj]
        change (a.val ∆ w.val).card = 1
        rw [h, Finset.card_singleton]
      have heq : w.val ∆ b.val = (a.val ∆ b.val).erase i := by
        ext j
        by_cases hj : j = i
        · subst j
          simp [w, Finset.mem_symmDiff, hb]
        · simp [w, Finset.mem_symmDiff, hj]
      have hc : (w.val ∆ b.val).card + 1 = n := by
        rw [heq, Finset.card_erase_add_one (Finset.mem_symmDiff.mpr (.inl ⟨ha, hb⟩)), hd]
      obtain ⟨p, hp⟩ := ih (w.val ∆ b.val).card (by omega) w b rfl
      exact ⟨.cons hw p, by rw [Walk.length_cons, hp, hc]⟩
    obtain ⟨i, hi⟩ := Finset.symmDiff_nonempty.mpr he
    rcases Finset.mem_symmDiff.mp hi with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact step x y i hx hy hn
    · obtain ⟨p, hp⟩ := step y x i hy hx (by rwa [symmDiff_comm])
      exact ⟨p.reverse, by simpa using hp⟩

theorem connected (G : SimpleGraph ι) : (graph G).Connected where
  nonempty := ⟨origin G⟩
  preconnected x y := ⟨(walk x y).choose⟩

theorem distance (x y : Vertex G) : (graph G).dist x y = (x.val ∆ y.val).card := by
  obtain ⟨p, hp⟩ := walk x y
  obtain ⟨q, hq⟩ := (connected G).exists_walk_length_eq_dist x y
  apply le_antisymm ((dist_le p).trans_eq hp)
  have h := FiniteSupportCube.card_le_length (q.map (forget G))
  rw [Walk.length_map, hq] at h
  exact h

theorem walls (G : SimpleGraph ι) : (graph G).IsWallMap (row G) := by
  apply (connected G).isWallMap_iff.mpr
  intro x y
  rw [distance, row, row, ← Finset.coe_symmDiff, ncard_coe_finset]

end

variable {G}

open WallDual

theorem consistent_iff (s : Set ι) : Consistent (row G) s ↔ G.IsClique s := by
  classical
  constructor
  · intro h i hi j hj hn
    obtain ⟨x, hx, hy⟩ := h i j
    exact x.property ((show i ∈ row G x ↔ i ∈ s from hx).mpr hi)
      ((show j ∈ row G x ↔ j ∈ s from hy).mpr hj) hn
  · intro h i j
    let t := s ∩ {i, j}
    have hf : t.Finite := ((finite_singleton j).insert i).subset inter_subset_right
    have hc : G.IsClique ↑hf.toFinset := by
      rw [hf.coe_toFinset]
      exact Set.Pairwise.mono inter_subset_left h
    refine ⟨⟨_, hc⟩, ?_, ?_⟩
    · change i ∈ hf.toFinset ↔ i ∈ s
      simp [t]
    · change j ∈ hf.toFinset ↔ j ∈ s
      simp [t]

theorem median [DecidableEq ι] (G : SimpleGraph ι) : (graph G).IsMedianGraph := by
  apply ((walls G).isMedianGraph_iff (connected G)).mpr
  intro a b c
  let t := (a.val ∩ b.val) ∪ (b.val ∩ c.val) ∪ (c.val ∩ a.val)
  have he : (t : Set ι) = wallMajority (row G a) (row G b) (row G c) := by
    simp [t, row, wallMajority, Set.union_assoc]
  have hc : G.IsClique (t : Set ι) := by
    rw [he, ← consistent_iff]
    exact majority_consistent ((consistent_iff _).mpr a.property)
      ((consistent_iff _).mpr b.property) ((consistent_iff _).mpr c.property)
  exact ⟨⟨t, hc⟩, he⟩

theorem boundary_iff (s : Set ι) :
    (Consistent (row G) s ∧ s ∉ range (row G)) ↔ G.IsClique s ∧ s.Infinite := by
  classical
  rw [consistent_iff]
  constructor
  · rintro ⟨hc, hn⟩
    refine ⟨hc, fun hf ↦ hn ⟨⟨hf.toFinset, ?_⟩, hf.coe_toFinset⟩⟩
    rwa [hf.coe_toFinset]
  · rintro ⟨hc, hi⟩
    refine ⟨hc, ?_⟩
    rintro ⟨x, rfl⟩
    exact hi x.val.finite_toSet

theorem boundary_empty_of_locallyFinite (G : SimpleGraph ι) [G.LocallyFinite] :
    IsEmpty (Boundary (row G)) := by
  refine ⟨fun b ↦ ?_⟩
  obtain ⟨hc, hi⟩ := (boundary_iff b.val).mp b.property
  obtain ⟨i, hi'⟩ := hi.nonempty
  apply hi
  apply ((Set.toFinite (G.neighborSet i)).insert i).subset
  intro j hj
  exact or_iff_not_imp_left.mpr fun hn ↦ hc hi' hj (Ne.symm hn)

end SimpleGraph.Simplex
