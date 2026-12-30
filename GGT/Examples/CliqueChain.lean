/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.WallBall
public import GGT.Metric.Simplex
import Mathlib.Order.Interval.Finset.Nat

/-!
# Growing cliques and an empty wall boundary

**Source.** Bandelt and van de Vel,
[§2, p. 444](https://onlinelibrary.wiley.com/doi/pdfdirect/10.1112/plms/s3-58.3.439#page=6),
describe the simplex graph of a general graph. We use overlapping finite intervals
to construct a ball direction without a nonprincipal choice of sides.
-/

@[expose] public section

open SimpleGraph SimpleGraph.WallDual Set
open scoped symmDiff

namespace CliqueChain

def base : SimpleGraph ℕ where
  Adj i j := i ≠ j ∧ i ≤ 2 * j + 1 ∧ j ≤ 2 * i + 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

noncomputable instance : base.LocallyFinite := fun i ↦ by
  have h : (base.neighborSet i).Finite :=
    (finite_Iic (2 * i + 1)).subset fun _ hx ↦ hx.2.2
  exact h.fintype

abbrev graph := Simplex.graph base
abbrev walls := Simplex.row base
abbrev root := Simplex.origin base

def level (n : ℕ) : Simplex.Vertex base := by
  refine ⟨Finset.Icc n (2 * n + 1), ?_⟩
  intro i hi j hj hn
  simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
  exact ⟨hn, by omega, by omega⟩

theorem distance_root (x : Simplex.Vertex base) : graph.dist x root = x.val.card := by
  rw [Simplex.distance]
  change (x.val ∆ (⊥ : Finset ℕ)).card = x.val.card
  rw [symmDiff_bot]

theorem level_far (n : ℕ) : (level n) ∉ {x | graph.dist x root ≤ n} := by
  simp [distance_root, level]
  omega

/-- The overlap prevents any shortest path between successive levels from
entering the radius-n ball about the empty clique. -/
theorem interval_far (n : ℕ) (x : Simplex.Vertex base)
    (hx : x ∈ graph.vertexInterval (level n) (level (n + 1))) : n < graph.dist x root := by
  have hc : Finset.Icc (n + 1) (2 * n + 1) ⊆ x.val := by
    intro i hi
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
    have ha : i ∈ walls (level n) := Finset.mem_Icc.mpr ⟨by omega, hu⟩
    have hb : i ∈ walls (level (n + 1)) := Finset.mem_Icc.mpr ⟨hl, by omega⟩
    by_contra hn
    have h := ((Simplex.walls base).mem_vertexInterval_iff (Simplex.connected base)).mp hx
    exact Set.disjoint_left.mp h (show i ∈ walls (level n) ∆ walls x from
      Set.mem_symmDiff.mpr (.inl ⟨ha, hn⟩))
      (Set.mem_symmDiff.mpr (.inr ⟨hb, hn⟩))
  have h := Finset.card_le_card hc
  rw [Nat.card_Icc] at h
  rw [distance_root]
  omega

def part (n : ℕ) := graph.componentComplMk (level_far n)

theorem step (n : ℕ) : (part (n + 1)).supp ⊆ (part n).supp := by
  have hs : {x | graph.dist x root ≤ n} ⊆ {x | graph.dist x root ≤ n + 1} :=
    fun x hx ↦ Nat.le_succ_of_le hx
  have hx : level (n + 1) ∈ part n := by
    by_contra hn
    have c := Simplex.connected base
    obtain ⟨q, hq⟩ := c.exists_walk_length_eq_dist (level n) (level (n + 1))
    obtain ⟨z, hz, hk⟩ := q.reverse.meets_cut hn (graph.componentComplMk_mem (level_far n))
    exact (interval_far n z (c.mem_vertexInterval_of_shortest hq
      (by simpa [Walk.support_reverse] using hz))).not_ge hk
  exact (ComponentCompl.hom_eq_iff_le _ hs _).mp
    ((ComponentCompl.hom_eq_iff_not_disjoint _ hs _).mpr
      (Set.not_disjoint_iff.mpr ⟨_, graph.componentComplMk_mem (level_far (n + 1)), hx⟩))

def direction : graph.BallEnd root where
  part := part
  nested := by
    intro m n h
    induction h with
    | refl => exact Subset.rfl
    | step h ih => exact (step _).trans ih

theorem empty_boundary : IsEmpty (Boundary walls) :=
  Simplex.boundary_empty_of_locallyFinite base

theorem not_surjective :
    ¬ Function.Surjective (fun b : Boundary walls ↦
      b.toBallEnd (Simplex.walls base) (Simplex.median base) root) := by
  intro h
  obtain ⟨b, _⟩ := h direction
  exact empty_boundary.false b

end CliqueChain
