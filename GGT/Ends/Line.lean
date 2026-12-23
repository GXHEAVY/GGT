/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Tree.Line
public import GGT.Ends.Ray
import Mathlib.Data.Int.Interval

/-!
# The two ends of a geodesic line

**Source.** Druţu and Kapovich, *Geometric Group Theory*,
[Exercise 9.4(1)](https://www.math.ucdavis.edu/~kapovich/EPR/ggt.pdf#page=308)
concerns the real line. Here integer coordinates cover every vertex of a graph.
-/

public section

namespace SimpleGraph

open Opposite Filter

variable {V : Type*} {D : SimpleGraph V}

/-- If a geodesic line covers the graph, its two rays give all the ends. -/
theorem IsGeodesicLine.card_ends {l : ℤ → V} (h : D.IsGeodesicLine l)
    (hs : Function.Surjective l) : Nat.card D.end = 2 := by
  classical
  obtain ⟨p, hp⟩ := exists_end_of_ray (D := D) (fun n ↦ l n)
    (fun _ _ he ↦ by simpa using h.injective he)
    (fun n ↦ by rw [← dist_eq_one_iff_adj, h.dist]; omega)
  obtain ⟨q, hq⟩ := exists_end_of_ray (D := D) (fun n ↦ l (-n : ℤ))
    (fun _ _ he ↦ by simpa using h.injective he)
    (fun n ↦ by rw [← dist_eq_one_iff_adj, h.dist]; omega)
  refine Nat.card_eq_two_iff.mpr ⟨p, q, ?_, ?_⟩
  · rintro rfl
    let e := Equiv.ofBijective l ⟨h.injective, hs⟩
    have coord (i : ℤ) : e.symm (l i) = i := e.symm_apply_apply i
    obtain ⟨n, ⟨hn, hn'⟩, hpos⟩ :=
      (((hp {l 0}).and (hq {l 0})).and (eventually_ge_atTop 1)).exists
    have he := ComponentCompl.eq_of_mem (D := D) (K := ↑({l 0} : Finset V))
      (fun x ↦ 0 < e.symm x) (by
        intro a b ha hb hab
        obtain ⟨i, rfl⟩ := hs a
        obtain ⟨j, rfl⟩ := hs b
        simp only [Finset.coe_singleton, Set.mem_singleton_iff, h.injective.eq_iff] at ha hb
        rw [← dist_eq_one_iff_adj, h.dist] at hab
        rw [coord, coord]
        exact propext (by omega)) hn hn'
    rw [coord, coord] at he
    exact (show ¬ 0 < -(n : ℤ) by omega) (he.mp (by omega))
  · apply Set.eq_univ_of_forall
    intro e
    by_contra he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at he
    obtain ⟨K, hK⟩ := exists_disjoint_components he.1
    obtain ⟨L, hL⟩ := exists_disjoint_components he.2
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hp K).and (hq L))
    apply end_component_infinite e (K ∪ L)
    refine ((Set.finite_Icc (-(N : ℤ)) N).image l).subset ?_
    intro y hy
    obtain ⟨x, rfl⟩ := hs y
    refine ⟨x, ?_, rfl⟩
    rw [Set.mem_Icc]
    constructor
    · by_contra hx
      have hm := (hN (-x).toNat (by omega)).2
      rw [show -(((-x).toNat : ℕ) : ℤ) = x by omega] at hm
      exact Set.disjoint_left.mp hL (end_subset e Finset.subset_union_right hy) hm
    · by_contra hx
      have hm := (hN x.toNat (by omega)).1
      rw [show (x.toNat : ℤ) = x by omega] at hm
      exact Set.disjoint_left.mp hK (end_subset e Finset.subset_union_left hy) hm

end SimpleGraph
