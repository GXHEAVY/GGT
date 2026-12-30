/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.DiamondDual

/-!
# Nearest points in two layers of a grid

**Sources.** Eppstein, [§2, Figure 1 and pp. 2–3](https://arxiv.org/pdf/0807.2218#page=2),
gives the two integer layers. Nica,
[Proposition 4.9](https://msp.org/agt/2004/4-1/agt-v4-n1-p16-p.pdf#page=10),
gives generation by medians. We measure distance to the layers and
realise each grid point in a single median of nearest vertices when
there are at least three coordinates.
-/

@[expose] public section

open SimpleGraph

namespace IntegerGrid

variable {ι : Type*} [Fintype ι]

def height (x : ι → ℤ) : ℤ := ∑ i, x i

def adjustment (x : ι → ℤ) : ℤ :=
  if height x ≤ 0 then -height x else 1 - height x

def depth (x : ι → ℤ) : ℕ := (adjustment x).natAbs

theorem height_bound (x y : ι → ℤ) : (height x - height y).natAbs ≤ (graph ι).dist x y := by
  classical
  rw [(steps ι).dist]
  change (∑ i, x i - ∑ i, y i).natAbs ≤ taxi x y
  rw [← Finset.sum_sub_distrib]
  unfold taxi
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem depth_le (x : ι → ℤ) {y : ι → ℤ} (hy : y ∈ layers ι) :
    depth x ≤ (graph ι).dist x y := by
  have : height y = 0 ∨ height y = 1 := hy
  apply le_trans _ (height_bound x y)
  unfold depth adjustment
  split <;> omega

section

variable [DecidableEq ι]

/-- Correct the sum along a single axis. -/
def correct (x : ι → ℤ) (i : ι) : ι → ℤ := Function.update x i (x i + adjustment x)

theorem correct_mem (x : ι → ℤ) (i : ι) : correct x i ∈ layers ι := by
  have hs : height (correct x i) = height x + adjustment x := by
    unfold height correct
    rw [sum_update]
    omega
  change height (correct x i) = 0 ∨ height (correct x i) = 1
  rw [hs]
  unfold adjustment
  split <;> omega

theorem dist_correct (x : ι → ℤ) (i : ι) :
    (graph ι).dist x (correct x i) = depth x := by
  have h : ∀ j, j ≠ i → correct x i j = x j := fun _ hj ↦ Function.update_of_ne hj _ _
  have ht := taxi_split x h
  rw [dist_comm, (steps ι).dist]
  change taxi (correct x i) x = _
  have hz : taxi x x = 0 := by simp [taxi]
  rw [hz, show correct x i i = _ from Function.update_self ..] at ht
  unfold depth
  omega

theorem dist_correct_correct (x : ι → ℤ) {i j : ι} (hij : i ≠ j) :
    (graph ι).dist (correct x i) (correct x j) = 2 * depth x := by
  have h : ∀ k, k ≠ i → correct x i k = x k := fun _ hk ↦ Function.update_of_ne hk _ _
  have ht := taxi_split (correct x j) h
  have hj : correct x j i = x i := Function.update_of_ne hij _ _
  have hd : taxi x (correct x j) = depth x := ((steps ι).dist _ _).symm.trans (dist_correct x j)
  rw [hd, hj, show correct x i i = _ from Function.update_self ..] at ht
  rw [(steps ι).dist]
  change taxi (correct x i) (correct x j) = _
  unfold depth at *
  omega

theorem median_correct (x : ι → ℤ) {i j k : ι} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) : (graph ι).IsMedianVertex (correct x i) (correct x j) (correct x k) x := by
  have hp {a b : ι} (h : a ≠ b) : x ∈ (graph ι).vertexInterval (correct x a) (correct x b) := by
    rw [(steps ι).connected.mem_vertexInterval, dist_correct_correct x h,
      dist_comm (u := correct x a), dist_correct, dist_correct, two_mul]
  exact ⟨hp hij, hp hki, hp hkj⟩

end

/-- A lower bound for each pair in any triple realising the given median. -/
theorem pair_lower {x a b : ι → ℤ} (ha : a ∈ layers ι) (hb : b ∈ layers ι)
    (hx : x ∈ (graph ι).vertexInterval a b) : 2 * depth x ≤ (graph ι).dist a b := by
  rw [← (steps ι).connected.mem_vertexInterval.mp hx, dist_comm (u := a), two_mul]
  exact Nat.add_le_add (depth_le x ha) (depth_le x hb)

/-- A witness attaining all three lower bounds at once, even at depth zero. -/
theorem nearest_triple (hn : 2 < Fintype.card ι) (x : ι → ℤ) :
    ∃ a b c : layers ι, (graph ι).IsMedianVertex a.val b.val c.val x ∧
      (graph ι).dist x a.val = depth x ∧ (graph ι).dist x b.val = depth x ∧
      (graph ι).dist x c.val = depth x ∧ (graph ι).dist a.val b.val = 2 * depth x ∧
      (graph ι).dist b.val c.val = 2 * depth x ∧ (graph ι).dist c.val a.val = 2 * depth x := by
  classical
  let f : Fin 3 ↪ ι := (Fin.castLEEmb hn).trans (Fintype.equivFin ι).symm.toEmbedding
  have h01 := f.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h20 := f.injective.ne (show (2 : Fin 3) ≠ 0 by decide)
  have h21 := f.injective.ne (show (2 : Fin 3) ≠ 1 by decide)
  exact ⟨⟨_, correct_mem x (f 0)⟩, ⟨_, correct_mem x (f 1)⟩, ⟨_, correct_mem x (f 2)⟩,
    median_correct x h01 h20 h21, dist_correct x _, dist_correct x _, dist_correct x _,
    dist_correct_correct x h01, dist_correct_correct x h21.symm, dist_correct_correct x h20⟩

theorem depth_eq_zero (x : ι → ℤ) : depth x = 0 ↔ x ∈ layers ι := by
  change depth x = 0 ↔ height x = 0 ∨ height x = 1
  unfold depth adjustment
  split <;> omega

theorem no_gate [Nontrivial ι] {x : ι → ℤ} (hx : x ∉ layers ι) (a : ι → ℤ) :
    ¬ (graph ι).IsGate (layers ι) x a := by
  classical
  intro h
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have he (k : ι) : a = correct x k := by
    apply h.eq_of_nearest (steps ι).connected (correct_mem x k)
    rw [dist_correct]
    exact depth_le x h.1
  have hd := dist_correct_correct x hij
  rw [← he i, ← he j, dist_self] at hd
  exact hx ((depth_eq_zero x).mp (by omega))

end IntegerGrid
