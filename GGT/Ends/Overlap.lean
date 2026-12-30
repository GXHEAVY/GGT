/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.WallBall
public import GGT.Metric.Simplex

/-!
# A ball direction from overlapping cliques

**Sources.** Bandelt and van de Vel,
[§2.1 and Proposition 2.2, p. 444](https://onlinelibrary.wiley.com/doi/pdfdirect/10.1112/plms/s3-58.3.439#page=6),
give the simplex graph metric. We use common labels to obtain nested
components as in [Krön, proof of Theorem 5](https://arxiv.org/pdf/math/0010033#page=11).
-/

@[expose] public section

open Set
open scoped symmDiff

namespace SimpleGraph.Simplex

variable {ι : Type*} [DecidableEq ι] {G : SimpleGraph ι}

theorem dist_origin (x : Vertex G) : (graph G).dist x (origin G) = x.val.card := by
  rw [distance]
  change (x.val ∆ (⊥ : Finset ι)).card = x.val.card
  rw [symmDiff_bot]

theorem inter_subset_of_interval {a b x : Vertex G}
    (hx : x ∈ (graph G).vertexInterval a b) : a.val ∩ b.val ⊆ x.val := by
  intro i hi
  obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hi
  by_contra hn
  have h := ((walls G).mem_vertexInterval_iff (connected G)).mp hx
  exact Set.disjoint_left.mp h (show i ∈ row G a ∆ row G x from
    Set.mem_symmDiff.mpr (.inl ⟨ha, hn⟩)) (Set.mem_symmDiff.mpr (.inr ⟨hb, hn⟩))

variable (a : ℕ → Vertex G) (h : ∀ n, n < ((a n).val ∩ (a (n + 1)).val).card)
include h

theorem overlap_far (n : ℕ) : a n ∉ {x | (graph G).dist x (origin G) ≤ n} := by
  change ¬ (graph G).dist (a n) (origin G) ≤ n
  rw [dist_origin]
  exact (lt_of_lt_of_le (h n) (Finset.card_le_card Finset.inter_subset_left)).not_ge

/-- Each pair of consecutive cliques shares enough labels to keep every shortest
path between them outside the corresponding closed ball. -/
def ofOverlap : (graph G).BallEnd (origin G) where
  part n := (graph G).componentComplMk (overlap_far a h n)
  nested := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | @step n _ ih =>
      apply Set.Subset.trans _ ih
      have hs : {x | (graph G).dist x (origin G) ≤ n} ⊆
          {x | (graph G).dist x (origin G) ≤ n + 1} := fun _ hx ↦ Nat.le_succ_of_le hx
      have hx : a (n + 1) ∈ (graph G).componentComplMk (overlap_far a h n) := by
        by_contra hn
        have c := connected G
        obtain ⟨q, hq⟩ := c.exists_walk_length_eq_dist (a n) (a (n + 1))
        obtain ⟨z, hz, hk⟩ := q.reverse.meets_cut hn
          ((graph G).componentComplMk_mem (overlap_far a h n))
        have hz' := c.mem_vertexInterval_of_shortest hq
          (show z ∈ q.support by simpa [Walk.support_reverse] using hz)
        change (graph G).dist z (origin G) ≤ n at hk
        rw [dist_origin] at hk
        exact (h n).not_ge ((Finset.card_le_card (inter_subset_of_interval hz')).trans hk)
      exact (ComponentCompl.hom_eq_iff_le _ hs _).mp
        ((ComponentCompl.hom_eq_iff_not_disjoint _ hs _).mpr
          (Set.not_disjoint_iff.mpr ⟨_, (graph G).componentComplMk_mem
            (overlap_far a h (n + 1)), hx⟩))

end SimpleGraph.Simplex
