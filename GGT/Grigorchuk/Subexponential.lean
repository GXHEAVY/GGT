/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Grigorchuk.WeightedBall
public import GGT.Growth.Contracting
public import GGT.Amenability.InvariantProbability
public import GGT.Amenability.SchreierBall
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Subexponential growth and amenability of the first Grigorchuk group

**Source.** Laurent Bartholdi, [*The growth of Grigorchuk's torsion group*,
Propositions 4.2–4.3](https://arxiv.org/pdf/math/0012108#page=3).
We use one level of the binary tree at a time and prove the qualitative
upper bound for every finite generating family.
-/

public section

open Set Filter InfiniteBinaryTree InfiniteBinaryTree.TreeAut

theorem Group.Generators.wordGrowth_le_pow {H ι : Type*} [Group H] [Finite ι]
    (P : Generators H ι) (n : ℕ) : P.wordGrowth n ≤ P.wordGrowth 1 ^ n := by
  induction n with
  | zero => simp [wordGrowth, wordLength_eq_zero_iff]
  | succ n ih =>
    rw [pow_succ]
    exact (P.wordGrowth_add_le n 1).trans (Nat.mul_le_mul_right _ ih)

namespace Grigorchuk

/-- Partition the available combined cost m between the two sections.
The factor two records the permutation of the children of the root. -/
theorem weightedGrowth_sections (n m : ℕ) (hm : 5 * (n + 3) / 6 ≤ m) :
    weightedGrowth n ≤ ∑ i ∈ Finset.range (m + 1),
      2 * (weightedGrowth i * weightedGrowth (m - i)) := by
  let R := Finset.range (m + 1)
  let B (i : ℕ) := (univ : Set Bool) ×ˢ (weightedBall i ×ˢ weightedBall (m - i))
  let F (p : Bool × TreeAut × TreeAut) := phi p.2.1 p.2.2 * rootSwap p.1
  have hf (i) : (B i).Finite :=
    finite_univ.prod ((finite_weightedBall _).prod (finite_weightedBall _))
  have hs : weightedBall n ⊆ ⋃ i ∈ R, F '' B i := by
    rintro _ ⟨w, hw, rfl⟩
    let t := reduce w
    have ht : cost t ≤ n := (cost_reduce_le w).trans hw
    have he : 6 * sectionCost t ≤ 5 * (cost t + 3) := sectionCost_le (reduced_reduce _)
    unfold sectionCost at he
    refine mem_iUnion₂.mpr ⟨cost (sections t).2.1, Finset.mem_range.mpr (by omega),
      ((sections t).1, eval (sections t).2.1, eval (sections t).2.2),
      ⟨mem_univ _, ⟨_, le_rfl, rfl⟩, ⟨(sections t).2.2, by omega, rfl⟩⟩, ?_⟩
    exact (eval_sections t).symm.trans (eval_reduce w)
  refine (ncard_le_ncard hs (R.finite_toSet.biUnion fun i _ ↦ (hf i).image F)).trans ?_
  apply (R.set_ncard_biUnion_le (fun i ↦ F '' B i)).trans
  refine Finset.sum_le_sum fun i _ ↦ (ncard_image_le (hf i)).trans ?_
  simp [B, ncard_prod, weightedGrowth]

theorem weightedGrowth_pair (n m : ℕ) (hm : 5 * (n + 3) / 6 ≤ m) :
    ∃ i ≤ m, weightedGrowth n ≤ 2 * (m + 1) * (weightedGrowth i * weightedGrowth (m - i)) := by
  let R := Finset.range (m + 1)
  let f := fun i ↦ 2 * (weightedGrowth i * weightedGrowth (m - i))
  obtain ⟨i, hi, hx⟩ := R.exists_max_image f ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi), (weightedGrowth_sections n m hm).trans ?_⟩
  apply (R.sum_le_card_nsmul f (f i) hx).trans
  simp only [R, f, Finset.card_range, smul_eq_mul]
  exact le_of_eq (by ring)

theorem weightedGrowth_subexponential : HasSubexponentialGrowth weightedGrowth := by
  have hf : HasSubexponentialGrowth (fun n ↦ 2 * (n + 1)) :=
    .of_polynomial_bound 4 1 (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [pow_one]
      omega)
  apply HasSubexponentialGrowth.of_contracting_pair (q := 7) (by decide) hf
  · exact ⟨_, fun n ↦ (weightedGrowth_le n).trans (letterGenerators.wordGrowth_le_pow n)⟩
  filter_upwards [eventually_ge_atTop 105] with n hn
  let m := 5 * (n + 3) / 6
  obtain ⟨i, hi, hx⟩ := weightedGrowth_pair n m le_rfl
  unfold m at *
  exact ⟨i, _, by omega, hx.trans (Nat.mul_le_mul_right _ (by omega))⟩

theorem subexponential {ι : Type*} [Finite ι] (P : Group.Generators G ι) :
    HasSubexponentialGrowth P.wordGrowth :=
  (letterGenerators.subexponential_wordBall_iff P).mp
    ((weightedGrowth_subexponential.comp_mul (C := 3) (by decide)).mono
      wordGrowth_le_weightedGrowth)

theorem amenable : MulAction.HasInvariantProbability G G :=
  letterGenerators.amenable_of_subexponential_growth (subexponential letterGenerators)

end Grigorchuk
