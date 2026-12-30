/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Ends.SectorDepth
public import GGT.Ends.Components

/-!
# One end and a missed sector

**Sources.** Ovchinnikov, [§2, pp. 2–3](https://arxiv.org/pdf/0704.0010#page=2),
defines the cube on finite subsets. For the comparison with ends see Chen,
Poulin, Tao and Tserunyan, [§2.G](https://arxiv.org/pdf/2308.13010v2#page=18).
Here the coordinate set is infinite and a single fresh coordinate bypasses
any finite cut.
-/

@[expose] public section

open SimpleGraph Opposite
open scoped symmDiff

namespace FiniteSupportCube

variable {ι : Type*} [DecidableEq ι] [Infinite ι]

omit [DecidableEq ι] in
private theorem fresh (K : Finset (Finset ι)) (x y : Finset ι) :
    ∃ i, i ∉ x ∧ i ∉ y ∧ ∀ v ∈ K, i ∉ v := by
  classical
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (x ∪ y ∪ K.biUnion id)
  simp only [Finset.mem_union, Finset.mem_biUnion, id_eq, not_or, not_exists, not_and] at hi
  exact ⟨i, hi.1.1, hi.1.2, hi.2⟩

omit [Infinite ι] in
theorem adj_insert {x : Finset ι} {i : ι} (hi : i ∉ x) :
    (graph ι).Adj x (insert i x) := by
  have he : x ∆ insert i x = {i} := by
      ext j
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      grind
  change (x ∆ insert i x).card = 1
  rw [he, Finset.card_singleton]

theorem mem_component {K : Finset (Finset ι)} (C : (graph ι).ComponentCompl K)
    {y : Finset ι} (hy : y ∉ K) : y ∈ C := by
  obtain ⟨x, hx⟩ := C.nonempty
  obtain ⟨i, hix, hiy, hi⟩ := fresh K x y
  have avoid (v : Finset ι) : insert i v ∉ (K : Set (Finset ι)) :=
    fun hk ↦ hi _ hk (Finset.mem_insert_self _ _)
  have hx' := ComponentCompl.mem_of_adj _ _ hx (avoid x) (adj_insert hix)
  suffices insert i y ∈ C from
    ComponentCompl.mem_of_adj _ _ this hy (adj_insert hiy).symm
  by_contra hn
  obtain ⟨p, hp⟩ := (connected ι).exists_walk_length_eq_dist (insert i y) (insert i x)
  obtain ⟨v, hv, hk⟩ := p.meets_cut hn hx'
  have hcv := ((walls ι).isHalfspace (connected ι) i).1
  exact hi v hk (hcv _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_self _ _)
    ((connected ι).mem_vertexInterval_of_shortest hp hv))

theorem one_end (ι : Type*) [DecidableEq ι] [Infinite ι] : Nat.card (graph ι).end = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨?_, ⟨(allPositive ι).toEnd (walls ι) (median ι)⟩⟩
  constructor
  intro e f
  by_contra hn
  obtain ⟨K, hd⟩ := exists_disjoint_components hn
  obtain ⟨x, hx⟩ := (e.val (op K)).nonempty
  exact Set.disjoint_left.mp hd hx (mem_component _ (ComponentCompl.notMem_of_mem hx))

def singletons (ι : Type*) : Set (Finset ι) := {x | x.card = 1}

theorem singleton_in_component (e : (graph ι).end) (K : Finset (Finset ι)) :
    ∃ x ∈ singletons ι, x ∈ (e.val (op K)).supp := by
  obtain ⟨i, _, _, hi⟩ := fresh K ∅ ∅
  exact ⟨{i}, Finset.card_singleton _, mem_component _ fun h ↦ hi _ h (Finset.mem_singleton_self i)⟩

omit [Infinite ι] in
theorem missing_sector (b : Choice ι) {i j : ι} (hi : i ∈ b.val) (hj : j ∈ b.val)
    (hij : i ≠ j) :
    ¬ ∃ x ∈ b.sector {i, j}, (graph ι).MedianClosure (singletons ι) x := by
  rintro ⟨x, hx, hm⟩
  have hs := WallDual.side_halfspace (walls ι) (connected ι) b.val
  obtain ⟨y, hy, h, h'⟩ := hm.pair (hs i) (hs j) (hx i (by simp)) (hx j (by simp))
  have hsub : ({i, j} : Finset ι) ⊆ y :=
    Finset.insert_subset (h.mpr hi) (Finset.singleton_subset_iff.mpr (h'.mpr hj))
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair_eq_two_iff.mpr hij, show y.card = 1 from hy] at hle
  omega

omit [Infinite ι] in
theorem misses_some_sector (b : Choice ι) :
    ∃ F, ¬ ∃ x ∈ b.sector F, (graph ι).MedianClosure (singletons ι) x := by
  obtain ⟨F, hf, hn⟩ := (infinite_support b).exists_subset_card_eq 2
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hn
  exact ⟨_, missing_sector b (hf (by simp)) (hf (by simp)) hij⟩

end FiniteSupportCube
