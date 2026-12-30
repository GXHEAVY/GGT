/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

import GGT.Ends.InfiniteIntersection
import GGT.FreeGroup.CayleyTree
import GGT.Tree.Hyperbolicity
import GGT.Metric.DoubleRay
import GGT.Examples.LineAutomorphisms

/-!
# Nearest points on tips and escape along distinct branches

**Sources.** Löh, [Theorem 2.3.1](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=55),
supplies the free Cayley tree. We test quasiconvexity and the role
of finite balls in the graph version of
Dey and Kapovich, [Corollary 2.7](https://arxiv.org/pdf/2301.02354v3#page=11).
-/

open SimpleGraph FreeGroup PeriodicLine Set

set_option linter.privateModule false

namespace FreeTest

variable {α : Type*}

def score (b : α → Bool) (x : FreeGroup α) : ℤ :=
  (FreeGroup.lift (fun i : α ↦ Multiplicative.ofAdd (if b i then (1 : ℤ) else -1)) x).toAdd

theorem lower (b : α → Bool) (x y : FreeGroup α) :
    (score b y - score b x).natAbs ≤
      (mulCayley (range (of (α := α)))).dist x y := by
  have h (u v : FreeGroup α)
      (e : (mulCayley (range (of (α := α)))).Adj u v) : line.dist (score b u) (score b v) ≤ 1 := by
    obtain ⟨_, _, ⟨i, rfl⟩, h⟩ := (mulCayley_adj' _ u v).mp e
    apply le_trans (geodesic.dist (score b u) (score b v)).le
    rcases h with rfl | rfl <;> cases he : b i <;> simp [score, he]
  simpa only [one_mul] using
    (geodesic.dist (score b x) (score b y)).symm.trans_le
      ((isTree_mulCayley α).connected.dist_le_mul_of_adj connected _ h x y)

theorem step (x : FreeGroup α) (a : α) (n : ℕ) :
    (mulCayley (range (of (α := α)))).dist x (x * of a ^ n) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    refine (isTree_mulCayley α).connected.dist_triangle.trans (Nat.add_le_add ih ?_)
    by_cases h : x * of a ^ n = x * of a ^ n * of a
    · rw [← h, dist_self]; decide
    exact (dist_eq_one_iff_adj.mpr ((mulCayley_adj' (range (of (α := α))) _ _).mpr
      ⟨h, _, ⟨a, rfl⟩, Or.inl rfl⟩)).le

end FreeTest

open FreeTest

namespace TipTest

abbrev D := mulCayley (range (of (α := Bool)))
theorem c : D.Connected := (isTree_mulCayley Bool).connected

def ray (n : ℕ) := of true ^ n
def tip (n : ℕ) := ray n * of false ^ n

theorem level (n : ℕ) : D.dist 1 (ray n) = n := by
  apply le_antisymm
  · simpa only [ray, one_mul] using step 1 true n
  simpa [D, score, ray] using lower (fun _ ↦ true) 1 (ray n)

theorem far (n : ℕ) : 2 * n ≤ D.dist 1 (tip n) := by
  have h := lower (fun _ ↦ true) 1 (tip n)
  simp [D, tip, ray, score] at h ⊢
  omega

theorem nearest (n : ℕ) : D.IsNearMinimizer 0 (range tip) (ray n) (tip n) ∧
    D.IsNearMinimizer 0 (range tip) (ray n) 1 := by
  have h (y) (hy : y ∈ range tip) : n ≤ D.dist (ray n) y := by
    obtain ⟨i, rfl⟩ := hy
    simpa [D, tip, ray, score] using lower id (ray n) (tip i)
  exact ⟨⟨mem_range_self _, fun y hy ↦ (step (ray n) false n).trans (h y hy)⟩,
    ⟨⟨0, by simp [tip, ray]⟩, fun y hy ↦ by rw [SimpleGraph.dist_comm, level]; exact h y hy⟩⟩

theorem ray_gromov : D.IsGromovSequence 1 ray := by
  have hd (i j : ℕ) (h : i ≤ j) : D.dist (ray i) (ray j) ≤ j - i := by
    simpa only [ray, ← pow_add, Nat.add_sub_of_le h] using step (ray i) true (j - i)
  refine fun k ↦ ⟨k + 1, fun i hi j hj ↦ ?_⟩
  rw [level, level]
  rcases le_total i j with h | h
  · have := hd i j h
    omega
  · rw [SimpleGraph.dist_comm]
    have := hd j i h
    omega

theorem represented :
    (GromovBoundary.mk (D := D) (o := 1) ⟨ray, ray_gromov⟩).Represented (range tip) := by
  have ht := c.hasThinTriangles_of_bound (isTree_mulCayley Bool).hasGromovProductBound
  have hm : D.SharesProducts 1 ray tip := by
    apply ray_gromov.shares_of_diagonal c ht
    refine fun k ↦ ⟨k + 1, fun i hi ↦ ?_⟩
    have hd : D.dist (ray i) (tip i) ≤ i := step (ray i) false i
    have := far i
    rw [level]
    omega
  exact ⟨⟨_, hm.symm.trans hm c ht⟩, GromovBoundary.sound hm.symm, fun i ↦ mem_range_self i⟩

example (Q : ℕ) : ¬ D.IsQuasiconvex Q (range tip) := by
  intro hq
  have ht := c.hasThinTriangles_of_bound (isTree_mulCayley Bool).hasGromovProductBound
  have he (n : ℕ) := hq.near_diameter c ht (nearest n).2 (nearest n).1
  obtain ⟨n, hn⟩ : ∃ k, ∀ j, D.dist 1 (tip j) ≤ k := ⟨_, he⟩
  have := (far (n + 1)).trans (hn (n + 1))
  omega

theorem top_qc : D.IsQuasiconvex 0 (↑(⊤ : Subgroup (FreeGroup Bool)) : Set _) := by
  intro x _ y _
  obtain ⟨w, hw⟩ := c.exists_walk_length_eq_dist x y
  exact ⟨w, hw, fun z _ ↦ ⟨z, Subgroup.mem_top _, dist_self.le⟩⟩

example : ∃ Q, D.IsQuasiconvex Q (↑((⊤ : Subgroup (FreeGroup Bool)) ⊓ ⊤) : Set _) := by
  have ht := c.hasThinTriangles_of_bound (isTree_mulCayley Bool).hasGromovProductBound
  exact (standardGenerators Bool).quasiconvex_inf ht top_qc top_qc

example : (↑((⊤ : Subgroup (FreeGroup Bool)) ⊓ ⊤) : Set (FreeGroup Bool)).Infinite := by
  have h := top_qc
  have ht := c.hasThinTriangles_of_bound (isTree_mulCayley Bool).hasGromovProductBound
  apply ((standardGenerators Bool).infinite_inf_iff_unbounded ht h h 1 (A := 0) (p := id)
    (fun x hx ↦ ⟨hx, fun y _ ↦ dist_self.trans_le (Nat.zero_le _)⟩)).mpr
  intro n
  exact ⟨ray (n + 1), Subgroup.mem_top _, Nat.lt_of_lt_of_eq (Nat.lt_succ_self n) (level _).symm⟩

end TipTest

namespace BranchTest

abbrev D := mulCayley (range (of (α := ℕ)))
theorem c : D.Connected := (isTree_mulCayley ℕ).connected

def term (i : ℕ) := of i ^ i

theorem level (n : ℕ) : D.dist 1 (term n) = n := by
  apply le_antisymm
  · simpa [term] using step 1 n n
  simpa [score, term] using lower (fun _ ↦ true) 1 (term n)

theorem apart (i j : ℕ) (h : i ≠ j) : i + j ≤ D.dist (term i) (term j) := by
  have he := lower (fun j ↦ decide (i = j)) (term i) (term j)
  simp [term, D, score, h] at he ⊢
  omega

example : ∃ C, D.HasThinTriangles C :=
  ⟨_, c.hasThinTriangles_of_bound (isTree_mulCayley ℕ).hasGromovProductBound⟩

example : D.IsQuasiconvex 0 univ := by
  intro x _ y _
  obtain ⟨w, hw⟩ := c.exists_walk_length_eq_dist x y
  exact ⟨w, hw, fun z _ ↦ ⟨z, trivial, dist_self.le⟩⟩

example (i : ℕ) : D.IsNearMinimizer 0 univ (term i) (term i) :=
  ⟨trivial, fun _ _ ↦ dist_self.trans_le (Nat.zero_le _)⟩

example : (∀ k : ℕ, ∃ i, k < D.dist 1 (term i)) ∧ ¬ D.AccumulatesIn 1 term univ := by
  refine ⟨fun k ↦ ⟨k + 1, by rw [level]; omega⟩, ?_⟩
  rintro ⟨f, hg, hf, _⟩
  obtain ⟨N, hn⟩ := hg 0
  have h := hn N le_rfl (N + 1) (Nat.le_succ N)
  simp only [Function.comp_apply, level] at h
  exact (apart (f N) (f (N + 1)) (hf (Nat.lt_succ_self N)).ne).not_gt (by simpa using h)

end BranchTest
