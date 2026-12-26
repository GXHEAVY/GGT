/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.FiniteIndex
public import GGT.GroupAction.SchreierBall

/-!
# Word spheres and points on long geodesics

**Source.** Tointon and Yadin, *Horofunctions on graphs of linear growth*,
[§2](https://arxiv.org/pdf/1608.03727#page=2).
We use successive differences of ball volumes to find small spheres.
The midpoint construction prepares an argument using ends.
-/

@[expose] public section

namespace Group.Generators

open Set

variable {G ι : Type*} [Group G] (P : Generators G ι)

def wordSphere (r : ℕ) : Set G := {x | P.wordLength x = r}

/-- Split a geodesic at a prescribed length. -/
theorem split_wordLength {g : G} {r t : ℕ} (hg : P.wordLength g = r + t) :
    ∃ a b : G, P.wordLength a = r ∧ P.wordLength b = t ∧ a * b = g := by
  obtain ⟨a, b, ha, hb, rfl⟩ := P.wordLength_le_add_iff.mp hg.le
  have := P.wordLength_mul_le a b
  exact ⟨a, b, by omega, by omega, rfl⟩

variable [Finite ι]

theorem finite_wordSphere (r : ℕ) : (P.wordSphere r).Finite :=
  (P.finite_wordBall r).subset fun _ h ↦ le_of_eq h

theorem wordGrowth_succ (n : ℕ) :
    P.wordGrowth (n + 1) = P.wordGrowth n + {x | P.wordLength x = n + 1}.ncard := by
  have he : {x | P.wordLength x ≤ n + 1} =
      {x | P.wordLength x ≤ n} ∪ {x | P.wordLength x = n + 1} := by
    ext x
    simp only [mem_ofPred_eq, mem_union]
    omega
  rw [wordGrowth, he]
  exact ncard_union_eq (disjoint_left.mpr fun x hx hy ↦
    Nat.not_succ_le_self n ((le_of_eq (Eq.symm hy)).trans hx))
    (P.finite_wordBall _) (P.finite_wordSphere _)

theorem wordGrowth_add_le (n m : ℕ) :
    P.wordGrowth (n + m) ≤ P.wordGrowth n * P.wordGrowth m := by
  have he : {x | P.wordLength x ≤ n + m} =
      (fun p : G × G ↦ p.1 * p.2) '' ({x | P.wordLength x ≤ n} ×ˢ {x | P.wordLength x ≤ m}) := by
    ext x
    simp only [mem_ofPred_eq, wordLength_le_add_iff, mem_image, Prod.exists, mem_prod]
    grind
  rw [wordGrowth, he]
  exact (ncard_image_le ((P.finite_wordBall n).prod (P.finite_wordBall m))).trans_eq ncard_prod

theorem wordGrowth_le_pow (n : ℕ) : P.wordGrowth n ≤ P.wordGrowth 1 ^ n := by
  induction n with
  | zero => simp [wordGrowth, wordLength_eq_zero_iff]
  | succ n ih =>
    rw [pow_succ]
    exact (P.wordGrowth_add_le n 1).trans (Nat.mul_le_mul_right _ ih)

theorem ncard_wordSphere_succ (r : ℕ) :
    (P.wordSphere (r + 1)).ncard = P.wordGrowth (r + 1) - P.wordGrowth r := by
  rw [wordGrowth_succ, Nat.add_sub_cancel_left]
  rfl

/-- Even a linear bound along an unbounded sequence suffices. -/
theorem small_spheres_of_linear {C : ℕ}
    (h : ∀ n, ∃ r ≥ n, P.wordGrowth r ≤ C * r) (n : ℕ) :
    ∃ r ≥ n, (P.wordSphere (r + 1)).ncard ≤ C := by
  by_contra! he
  have hl (k : ℕ) : (C + 1) * k ≤ P.wordGrowth (n + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hm := he (n + k) (by omega)
      rw [ncard_wordSphere_succ] at hm
      rw [Nat.mul_succ, ← Nat.add_assoc n k 1]
      omega
  obtain ⟨r, hr, hu⟩ := h (n + C * n + 1)
  have hh := hl (r - n)
  rw [Nat.add_sub_of_le (by omega : n ≤ r), Nat.add_mul, one_mul, Nat.mul_sub] at hh
  omega

variable [Infinite G]

theorem exists_wordLength_eq (r : ℕ) : ∃ g : G, P.wordLength g = r := by
  obtain ⟨g, hg⟩ := (P.finite_wordBall r).exists_notMem
  change ¬P.wordLength g ≤ r at hg
  obtain ⟨a, _, ha, _, _⟩ := P.split_wordLength
    (show P.wordLength g = r + (P.wordLength g - r) by omega)
  exact ⟨a, ha⟩

theorem radius_lt_wordGrowth (r : ℕ) : r < P.wordGrowth r := by
  induction r with
  | zero => exact P.wordGrowth_pos _
  | succ r ih =>
    obtain ⟨g, hg⟩ := P.exists_wordLength_eq (r + 1)
    have h := (ncard_pos (P.finite_wordSphere (r + 1))).mpr ⟨g, hg⟩
    rw [ncard_wordSphere_succ] at h
    omega

/-- At the midpoint of a segment of length 2r, every sphere of radius
1 through r meets both the ball about the initial vertex and its exterior.
The midpoint has been translated to the identity. -/
theorem exists_midpoint_cut (r : ℕ) :
    ∃ a : G, P.wordLength a = r ∧ ∀ m ≤ r, 0 < m →
      (∃ x ∈ P.wordSphere m, P.wordLength (a * x) ≤ r) ∧
      (∃ y ∈ P.wordSphere m, ¬P.wordLength (a * y) ≤ r) := by
  obtain ⟨g, hg⟩ := P.exists_wordLength_eq (r + r)
  obtain ⟨a, b, ha, hb, rfl⟩ := P.split_wordLength hg
  refine ⟨a, ha, fun m hm hp ↦ ?_⟩
  obtain ⟨u, v, hu, hv, he⟩ := P.split_wordLength
    (show P.wordLength a = (r - m) + m by omega)
  obtain ⟨y, z, hy, hz, hyz⟩ := P.split_wordLength
    (show P.wordLength b = m + (r - m) by omega)
  refine ⟨⟨v⁻¹, (P.wordLength_inv _).trans hv, ?_⟩, ⟨y, hy, ?_⟩⟩
  · rw [← he, mul_inv_cancel_right, hu]
    omega
  · rw [← hyz, ← mul_assoc] at hg
    have := P.wordLength_mul_le (a * y) z
    omega

end Group.Generators
