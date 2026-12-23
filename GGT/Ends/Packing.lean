/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.CutCount

/-!
# From branching balls to vertex expansion

**Source.** Lyons and Peres, *Probability on Trees and Networks*,
[Exercise 7.3 and proof of Theorem 7.6](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf).
We pack disjoint balls in the interior and cover the region using their
centres and the external boundary.
-/

public section

namespace SimpleGraph

open Set

variable {V : Type*} {D : SimpleGraph V}

private theorem exists_separated_cover (D : SimpleGraph V) (s : Finset V) (r : ℕ) :
    ∃ I : Finset V, I ⊆ s ∧ (I : Set V).Pairwise (fun x y ↦ r < D.dist x y) ∧
      ∀ x ∈ s, ∃ y ∈ I, D.dist x y ≤ r := by
  classical
  let T := s.powerset.filter fun (I : Finset V) ↦ (I : Set V).Pairwise (fun x y ↦ r < D.dist x y)
  have h : T.Nonempty := ⟨∅, by simp [T]⟩
  obtain ⟨I, hi, hm⟩ := T.exists_max_image Finset.card h
  obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hi
  refine ⟨I, Finset.mem_powerset.mp hs, hd, fun x hx ↦ ?_⟩
  by_contra! he
  have hn : x ∉ I := fun hi ↦ by simpa using he x hi
  have ht : insert x I ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset hx (Finset.mem_powerset.mp hs)), ?_⟩
    rw [Finset.coe_insert]
    exact hd.insert fun y hy _ ↦ ⟨he y hy, by rw [dist_comm]; exact he y hy⟩
  have := hm _ ht
  rw [Finset.card_insert_of_notMem hn] at this
  omega

namespace Connected

variable (c : D.Connected)

include c

/-- A ball missing the external boundary cannot leave the set containing its centre. -/
theorem mem_of_far_boundary {s : Set V} {x y : V} {r : ℕ}
    (hx : x ∈ s) (hd : D.dist y x ≤ r) (hf : ∀ z ∈ D.externalBoundary s, r < D.dist z x) :
    y ∈ s := by
  induction r generalizing y with
  | zero =>
    rwa [c.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hd)]
  | succ r ih =>
    have h : ∀ z ∈ D.externalBoundary s, r < D.dist z x :=
      fun z hz ↦ Nat.lt_of_succ_lt (hf z hz)
    rcases (c.dist_le_succ_iff y x r).mp hd with hy | ⟨z, hz, ha⟩
    · exact ih hy h
    by_contra ho
    exact (hf y (mem_externalBoundary.mpr ⟨⟨z, ih hz h, ha⟩, ho⟩)).not_ge hd

variable [D.LocallyFinite]

/-- The centres of separated branching balls in a region's interior are
no more numerous than its external boundary. -/
theorem card_le_externalBoundary_of_separated (s I : Finset V) (r : ℕ)
    (hb : ∀ i ∈ I, D.SeparatesThree {y | D.dist y i ≤ r})
    (hi : ∀ i ∈ I, ∀ y, D.dist y i ≤ r → y ∈ s)
    (hd : (I : Set V).Pairwise fun x y ↦ r + r < D.dist x y) :
    I.card ≤ (D.externalBoundary s).ncard := by
  classical
  let K := fun i ↦ (c.finite_closedBall i r).toFinset
  have hk (i y : V) : y ∈ K i ↔ D.dist y i ≤ r := (c.finite_closedBall i r).mem_toFinset
  rcases I.eq_empty_or_nonempty with he | hn
  · simp [he]
  refine (Nat.le_add_right _ 2).trans (c.card_add_two_le_externalBoundary K hn
    (fun i _ ↦ ⟨i, (hk i i).mpr (by simp)⟩) ?_ ?_
    (fun i hii y hy ↦ hi i hii y ((hk i y).mp hy)))
  · intro i hii
    rw [show (K i : Set V) = {y | D.dist y i ≤ r} from (c.finite_closedBall i r).coe_toFinset]
    exact hb i hii
  · intro i hii j hj hij
    have h := hd hii hj hij
    have out (z : V) (hz : z ∈ (K i : Set V)) : r < D.dist z j := by
      have hz' := (hk i z).mp hz
      rw [dist_comm] at hz'
      have := c.dist_triangle (u := i) (v := z) (w := j)
      omega
    have ho : j ∉ (K i : Set V) := fun h ↦ by simpa using out j h
    exact ⟨D.componentComplMk ho, fun y hy ↦
      c.mem_of_dist_le (D.componentComplMk_mem ho) ((hk j y).mp hy) out⟩

/-- If every radius-r ball separates three infinite components and doubled
balls have at most M vertices, the external vertex expansion is at least 1/(2M). -/
theorem expansion_of_branching_balls {r M : ℕ}
    (hb : ∀ x, D.SeparatesThree {y | D.dist y x ≤ r})
    (hm : ∀ x, {y | D.dist y x ≤ r + r}.ncard ≤ M) (s : Finset V) :
    s.card ≤ (D.externalBoundary s).ncard * (2 * M) := by
  classical
  have hf := finite_externalBoundary (D := D) (fun _ ↦ Set.toFinite _) s.finite_toSet
  let B := hf.toFinset
  let U := s.filter fun x ↦ ∀ y ∈ B, r < D.dist y x
  obtain ⟨I, hi, hd, hc⟩ := exists_separated_cover D U (r + r)
  have he : B.card = (D.externalBoundary s).ncard := by
    rw [← ncard_coe_finset, show (B : Set V) = _ from hf.coe_toFinset]
  have hI : I.card ≤ B.card := by
    rw [he]
    apply c.card_le_externalBoundary_of_separated s I r (fun i _ ↦ hb i) _ hd
    intro i hii y hy
    obtain ⟨his, hfar⟩ := Finset.mem_filter.mp (hi hii)
    exact c.mem_of_far_boundary (s := s) his hy (fun z hz ↦ hfar z (hf.mem_toFinset.mpr hz))
  let L := fun x ↦ (c.finite_closedBall x (r + r)).toFinset
  have cover : s ⊆ (I ∪ B).biUnion L := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ I ∪ B, D.dist x y ≤ r + r := by
      by_cases h : ∀ y ∈ B, r < D.dist y x
      · obtain ⟨y, hy, hxy⟩ := hc x (Finset.mem_filter.mpr ⟨hx, h⟩)
        exact ⟨y, Finset.mem_union_left _ hy, hxy⟩
      push Not at h
      obtain ⟨y, hy, hxy⟩ := h
      exact ⟨y, Finset.mem_union_right _ hy, by rw [dist_comm]; omega⟩
    exact Finset.mem_biUnion.mpr ⟨y, hy, (c.finite_closedBall y _).mem_toFinset.mpr hxy⟩
  have hL (x : V) (_ : x ∈ I ∪ B) : (L x).card ≤ M := by
    rw [← ncard_coe_finset, show (L x : Set V) = _ from (c.finite_closedBall x _).coe_toFinset]
    exact hm x
  refine (Finset.card_le_card cover).trans
    ((Finset.card_biUnion_le_card_mul _ L M hL).trans ?_)
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  have := Finset.card_union_le I B
  omega

end Connected

end SimpleGraph
