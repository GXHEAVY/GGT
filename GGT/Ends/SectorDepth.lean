/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.FiniteSupportCube
public import GGT.Ends.WallChoice

/-!
# Approximating a boundary choice by medians

**Sources.** Chen, Poulin, Tao and Tserunyan,
[§2.G](https://arxiv.org/pdf/2308.13010v2#page=18), describe the Roller boundary.
We apply the halfspace-pair test recalled by Bandelt, Chepoi and Eppstein
[after Proposition 6](https://arxiv.org/pdf/0905.4537#page=10) to finite sectors
and count the median rounds in the cube of finite subsets. Its boundary is
Bowditch's [Example 11.5](https://bhbowditch.com/papers/median-algebras.pdf#page=113).
-/

@[expose] public section

open SimpleGraph WallDual Opposite

namespace SimpleGraph.WallDual.Boundary

variable {V ι : Type*} {D : SimpleGraph V} {W : V → Set ι} (b : Boundary W)
  {s : Set V}

/-- Allow the two requested labels to be equal. -/
def PairWitnesses (s : Set V) : Prop :=
  ∀ i j, ∃ v ∈ s, v ∈ side W b.val i ∧ v ∈ side W b.val j

theorem sector_round (h : D.IsWallMap W) (g : D.IsMedianGraph) (hs : s.Nonempty)
    (hp : b.PairWitnesses s) (k : ℕ) (F : Finset ι) (hn : F.card ≤ medianCapacity k) :
    ∃ v ∈ D.medianRound s k, v ∈ b.sector F :=
  g.medianRound_helly hs (fun i ↦ (side_halfspace h g.connected b.val i).1) hp k F hn

theorem pairWitnesses_iff (h : D.IsWallMap W) (g : D.IsMedianGraph) (hs : s.Nonempty) :
    b.PairWitnesses s ↔ ∀ F, ∃ v ∈ b.sector F, D.MedianClosure s v := by
  classical
  constructor
  · intro hp F
    obtain ⟨v, hv, hw⟩ := b.sector_round h g hs hp F.card F
      ((Nat.le_add_right _ _).trans (le_medianCapacity F.card))
    exact ⟨v, hw, medianRound_subset_closure hv⟩
  · intro hg i j
    obtain ⟨v, hv, hm⟩ := hg {i, j}
    exact hm.pair (side_halfspace h g.connected b.val i) (side_halfspace h g.connected b.val j)
      (hv i (by simp)) (hv j (by simp))

theorem meets_component (h : D.IsWallMap W) (g : D.IsMedianGraph)
    (hs : s.Nonempty) (hp : b.PairWitnesses s) (K : Finset V) :
    ∃ v ∈ ((b.toEnd h g).val (op K)).supp, D.MedianClosure s v := by
  obtain ⟨F, hf⟩ := b.tendsTo_toEnd h g K
  obtain ⟨v, hv, hm⟩ := (b.pairWitnesses_iff h g hs).mp hp F
  exact ⟨v, hf hv, hm⟩

end SimpleGraph.WallDual.Boundary

namespace FiniteSupportCube

variable {ι : Type*}

abbrev Choice (ι : Type*) := Boundary (fun x : Finset ι ↦ (x : Set ι))

variable (b : Choice ι)

theorem infinite_support : b.val.Infinite :=
  fun hf ↦ b.property.2 ⟨hf.toFinset, hf.coe_toFinset⟩

theorem sparse_pair (s : Set ι) (i j : ι) : ∃ x ∈ sparse ι,
    (i ∈ x ↔ i ∈ s) ∧ (j ∈ x ↔ j ∈ s) := by
  classical
  exact ⟨({i, j} : Finset ι).filter (· ∈ s),
    (Finset.card_filter_le _ _).trans Finset.card_le_two, by simp, by simp⟩

/-- A coordinate choice is nonprincipal exactly when its support is infinite. -/
def boundaryEquiv (ι : Type*) : Choice ι ≃ {s : Set ι // s.Infinite} where
  toFun b := ⟨b.val, infinite_support b⟩
  invFun s := by
    refine ⟨s.val, fun i j ↦ ?_, ?_⟩
    · obtain ⟨x, _, hi, hj⟩ := sparse_pair s.val i j
      exact ⟨x, hi, hj⟩
    · rintro ⟨x, hx⟩
      exact s.property (hx ▸ x.finite_toSet)
  left_inv _ := rfl
  right_inv _ := rfl

def allPositive (ι : Type*) [Infinite ι] : Choice ι :=
  (boundaryEquiv ι).symm ⟨Set.univ, Set.infinite_univ⟩

theorem pair_witnesses : b.PairWitnesses (sparse ι) := sparse_pair b.val

/-- Only requests for positive coordinates contribute to the required weight. -/
noncomputable def positives (F : Finset ι) : Finset ι := by
  classical
  exact F.filter (· ∈ b.val)

variable [DecidableEq ι]

theorem depth_iff (k : ℕ) (F : Finset ι) :
    (∃ x ∈ (graph ι).medianRound (sparse ι) k, x ∈ b.sector F) ↔
    (positives b F).card ≤ medianCapacity k := by
  classical
  simp only [round_iff]
  constructor
  · rintro ⟨x, hx, hf⟩
    refine (Finset.card_le_card (show positives b F ⊆ x from ?_)).trans hx
    intro i hi
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp hi
    exact (hf i h).mpr h'
  · intro h
    refine ⟨positives b F, h, fun i hi ↦ ?_⟩
    change i ∈ F.filter (· ∈ b.val) ↔ i ∈ b.val
    simp [hi]

theorem sector_round_iff [Infinite ι] (k : ℕ) (F : Finset ι) :
    (∃ x ∈ (graph ι).medianRound (sparse ι) k, x ∈ (allPositive ι).sector F) ↔
    F.card ≤ medianCapacity k := by
  rw [depth_iff]
  have he : positives (allPositive ι) F = F := by
    classical
    exact Finset.filter_true_of_mem fun _ _ ↦ Set.mem_univ _
  rw [he]

theorem no_uniform_round (k : ℕ) :
    ∃ F, ¬ ∃ x ∈ (graph ι).medianRound (sparse ι) k, x ∈ b.sector F := by
  classical
  obtain ⟨F, hf, hn⟩ := (infinite_support b).exists_subset_card_eq (medianCapacity k + 1)
  have he : positives b F = F := Finset.filter_true_of_mem fun _ hi ↦ hf hi
  refine ⟨F, ?_⟩
  rw [depth_iff, he, hn]
  omega

end FiniteSupportCube
