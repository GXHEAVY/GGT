/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.AxisSteps
public import GGT.Metric.WallMedian

/-!
# Two adjacent layers of the integer grid

**Source.** Eppstein, [§2, pp. 2–3](https://arxiv.org/pdf/0807.2218#page=2),
defines generalised diamond graphs using two values of the coordinate sum
and states their isometry in the grid. We exhibit a decreasing unit move
at every point distinct from the target.
-/

@[expose] public section

open SimpleGraph

namespace IntegerGrid

variable {ι : Type*}

/-- Edges run along a single coordinate axis. -/
def graph (ι : Type*) : SimpleGraph (ι → ℤ) where
  Adj := AxisStep
  symm := by
    constructor
    rintro x y ⟨i, hi, he⟩
    exact ⟨i, hi.symm, fun j hj ↦ (he j hj).symm⟩
  loopless := by
    constructor
    rintro x ⟨i, hi, _⟩
    omega

variable [Fintype ι]

private theorem up [DecidableEq ι] (x y : ι → ℤ) {i : ι} (hi : x i < y i) :
    (graph ι).Adj x (Function.update x i (x i + 1)) ∧
    taxi (Function.update x i (x i + 1)) y < taxi x y := by
  have he (j : ι) (hj : j ≠ i) : x j = Function.update x i (x i + 1) j := by simp [hj]
  refine ⟨⟨i, Or.inl (by simp), he⟩, ?_⟩
  have ht := taxi_split y he
  rw [Function.update_self] at ht
  omega

private theorem down [DecidableEq ι] (x y : ι → ℤ) {i : ι} (hi : y i < x i) :
    (graph ι).Adj x (Function.update x i (x i - 1)) ∧
    taxi (Function.update x i (x i - 1)) y < taxi x y := by
  have he (j : ι) (hj : j ≠ i) : x j = Function.update x i (x i - 1) j := by simp [hj]
  refine ⟨⟨i, Or.inr (by simp), he⟩, ?_⟩
  have ht := taxi_split y he
  rw [Function.update_self] at ht
  omega

theorem steps (ι : Type*) [Fintype ι] : (graph ι).HasAxisSteps id := by
  classical
  refine ⟨fun _ _ a ↦ a, fun x y h ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rcases hi.lt_or_gt with hi | hi
  · exact ⟨_, up x y hi⟩
  · exact ⟨_, down x y hi⟩

theorem isMedianGraph (ι : Type*) [Finite ι] : (graph ι).IsMedianGraph := by
  let _ := Fintype.ofFinite ι
  apply ((steps ι).isWallMap.isMedianGraph_iff (steps ι).connected).mpr
  intro x y z
  refine ⟨fun i ↦ max (min (x i) (y i)) (max (min (y i) (z i)) (min (z i) (x i))), ?_⟩
  ext ⟨i, k⟩
  simp only [wallMajority, Set.mem_union, Set.mem_inter_iff, Function.comp_apply, id_eq,
    axisWalls, Set.mem_ofPred_eq]
  omega

/-- The vertices of the diamond graph. With three coordinates this is a honeycomb. -/
def layers (ι : Type*) [Fintype ι] : Set (ι → ℤ) :=
  {x | ∑ i, x i = 0 ∨ ∑ i, x i = 1}

def diamond (ι : Type*) [Fintype ι] := (graph ι).induce (layers ι)

instance : Nonempty (layers ι) := ⟨⟨0, Or.inl (by simp)⟩⟩

theorem sum_update [DecidableEq ι] (x : ι → ℤ) (i : ι) (a : ℤ) :
    ∑ j, Function.update x i a j = (∑ j, x j) + a - x i := by
  have he : ∑ j ∈ Finset.univ.erase i, Function.update x i a j =
      ∑ j ∈ Finset.univ.erase i, x j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), he, Function.update_self,
    ← Finset.add_sum_erase _ x (Finset.mem_univ i)]
  omega

private theorem exists_lt {x y : ι → ℤ} (hne : x ≠ y) (hs : ∑ i, x i ≤ ∑ i, y i) :
    ∃ i, x i < y i := by
  by_contra! hn
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact hs.not_gt (Finset.sum_lt_sum (fun j _ ↦ hn j)
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hn i) (Ne.symm hi)⟩)

theorem diamond_steps (ι : Type*) [Fintype ι] :
    (diamond ι).HasAxisSteps Subtype.val := by
  classical
  refine ⟨fun _ _ a ↦ a, fun x y h ↦ ?_⟩
  have hne : x.val ≠ y.val := fun he ↦ h (Subtype.ext he)
  have hy : ∑ i, y.val i = 0 ∨ ∑ i, y.val i = 1 := y.property
  rcases x.property with hx | hx
  · obtain ⟨i, hi⟩ := exists_lt hne (by omega)
    exact ⟨⟨Function.update x.val i (x.val i + 1), Or.inr (by
      rw [sum_update, hx]
      omega)⟩, up _ _ hi⟩
  · obtain ⟨i, hi⟩ := exists_lt hne.symm (by omega)
    exact ⟨⟨Function.update x.val i (x.val i - 1), Or.inl (by
      rw [sum_update, hx]
      omega)⟩, down _ _ hi⟩

end IntegerGrid
