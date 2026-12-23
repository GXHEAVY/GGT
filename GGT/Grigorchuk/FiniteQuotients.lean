/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Grigorchuk.Detection
public import GGT.Grigorchuk.Torsion
public import GGT.Grigorchuk.WeightedBall
public import GGT.Growth.ResidualGirth
public import Mathlib.Data.Nat.Log

/-!
# Finite 2-group quotients detecting Grigorchuk word balls

**Sources.** Lysenok, Myasnikov and Ushakov,
[Lemma 2.2](https://arxiv.org/pdf/0808.2502#page=5), and Bou-Rabee and Cornulier,
[§1](https://arxiv.org/pdf/1408.5837#page=1). Combining the section bound with
the index estimate for the level stabiliser gives an exponential upper bound
on residual girth for the standard generating family.
-/

public section

namespace Grigorchuk

open InfiniteBinaryTree InfiniteBinaryTree.TreeAut

instance stabilizerLevel_normal (n : ℕ) : (stabilizerLevel n).Normal where
  conj_mem f hf g v hv := by
    have he := hf (g⁻¹ v) (by rw [map_length, hv])
    rw [TreeAut.mul_apply, TreeAut.mul_apply, he, ← TreeAut.mul_apply, mul_inv_cancel]
    rfl

instance st_normal (n : ℕ) : (st n).Normal :=
  (stabilizerLevel_normal n).subgroupOf G

instance st_quotient_finite (n : ℕ) : Finite (G ⧸ st n) :=
  Finite.of_injective _ (stQuotEmbed_injective n)

theorem st_quotient_two_group (n : ℕ) : IsPGroup 2 (G ⧸ st n) :=
  isPGroup.to_quotient _

theorem eq_one_of_mem_st {k : ℕ} {g : G} (hg : g ∈ st (k + 3))
    (hl : letterGenerators.wordLength g ≤ 2 ^ k) : g = 1 := by
  obtain ⟨w, hw, he⟩ := (mem_wordBall_iff _ _).mp hl
  have hf : g.val ∈ stabilizerLevel (k + 3) := hg
  rw [← he] at hf
  exact Subtype.ext (he.symm.trans ((eval_eq_one_iff_level hw).mpr hf))

instance residuallyFinite : Group.ResiduallyFinite G := by
  refine Group.residuallyFinite_iff_exists_finiteIndex.mpr fun g hg ↦ ?_
  let n := letterGenerators.wordLength g
  exact ⟨st (n + 3), Subgroup.finiteIndex_of_finite_quotient,
    fun he ↦ hg (eq_one_of_mem_st he n.lt_two_pow_self.le)⟩

/-- The level k+3 quotient is injective on the closed radius-r ball when 2r ≤ 2^k. -/
theorem injOn_level_quotient {k r : ℕ} (h : 2 * r ≤ 2 ^ k) :
    Set.InjOn (QuotientGroup.mk' (st (k + 3))) {g | letterGenerators.wordLength g ≤ r} :=
  (letterGenerators.injOn_quotient_iff _ _).mpr fun _ hg hl ↦ eq_one_of_mem_st hg (hl.trans h)

theorem residualGirth_le_level (n : ℕ) :
    letterGenerators.residualGirth n ≤ (st (Nat.clog 2 n + 3)).index := by
  let : (st (Nat.clog 2 n + 3)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact letterGenerators.residualGirth_le _ fun _ hg hl ↦
    eq_one_of_mem_st hg (hl.trans (Nat.le_pow_clog (by decide) n))

theorem residualGirth_le_exp {n : ℕ} (hn : 0 < n) :
    letterGenerators.residualGirth n ≤ 2 ^ (16 * n) := by
  apply ((residualGirth_le_level n).trans (st_index_le _)).trans
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_add]
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with h | h
  · subst n
    decide
  have hp := Nat.pow_pred_clog_lt_self 2 h
  have hc := Nat.clog_pos (by decide : 1 < 2) h
  have he : 2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n).pred * 2 := by
    rw [← pow_succ, Nat.pred_eq_sub_one, Nat.sub_add_cancel hc]
  omega

end Grigorchuk
