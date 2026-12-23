/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.FiniteIndex
public import Mathlib.GroupTheory.ResiduallyFinite
import GGT.Growth.WordLength
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Residual girth and injectivity of word balls

**Source.** Bou-Rabee and Cornulier, [*Systolic growth of linear groups*,
§1](https://arxiv.org/pdf/1408.5837#page=1). We minimise the index of a
normal subgroup missing all nonidentity elements of the closed n-ball.
We work in residually finite groups so the minimum is a natural number.
-/

@[expose] public section

namespace Group

open Set

variable {G ι κ : Type*} [Group G]

/-- A single finite quotient detects all nonidentity elements of a finite set. -/
theorem ResiduallyFinite.separate_finite [ResiduallyFinite G] {s : Set G} (hs : s.Finite) :
    ∃ H : FiniteIndexNormalSubgroup G, ∀ g ∈ s, g ∈ H → g = 1 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨.ofSubgroup ⊤, by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨H, hH⟩ := ih
    by_cases hx : x = 1
    · refine ⟨H, ?_⟩
      rintro g (rfl | hg) h
      · exact hx
      · exact hH g hg h
    obtain ⟨K, hK⟩ := exists_finiteIndexNormalSubgroup_notMem x hx
    refine ⟨H ⊓ K, ?_⟩
    rintro g (rfl | hg) h
    · exact (hK h.2).elim
    exact hH g hg h.1

namespace Generators

variable (P : Generators G ι)

/-- The orbit criterion for the cosets of any subgroup, including nonnormal ones. -/
theorem injOn_quotient_iff (H : Subgroup G) (r : ℕ) :
    InjOn (fun g : G ↦ (g : G ⧸ H)) {g | P.wordLength g ≤ r} ↔
      ∀ g ∈ H, P.wordLength g ≤ 2 * r → g = 1 := by
  simpa only [MulAction.stabilizer_quotient, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    using P.injOn_smul_wordBall_iff ((1 : G) : G ⧸ H) r

variable [Finite ι] [ResiduallyFinite G]

theorem exists_separating_index (n : ℕ) :
    ∃ k, ∃ H : FiniteIndexNormalSubgroup G, H.toSubgroup.index = k ∧
      ∀ g ∈ H, P.wordLength g ≤ n → g = 1 := by
  obtain ⟨H, h⟩ := ResiduallyFinite.separate_finite (P.finite_wordBall n)
  exact ⟨_, H, rfl, fun g hg hlen ↦ h g hlen hg⟩

open Classical in
noncomputable def residualGirth (n : ℕ) := Nat.find (P.exists_separating_index n)

theorem exists_residualGirth (n : ℕ) :
    ∃ H : FiniteIndexNormalSubgroup G, H.toSubgroup.index = P.residualGirth n ∧
      ∀ g ∈ H, P.wordLength g ≤ n → g = 1 := by
  classical
  exact Nat.find_spec (P.exists_separating_index n)

theorem residualGirth_le {n : ℕ} (H : Subgroup G) [H.Normal] [H.FiniteIndex]
    (h : ∀ g ∈ H, P.wordLength g ≤ n → g = 1) :
    P.residualGirth n ≤ H.index := by
  classical
  exact Nat.find_min' (P.exists_separating_index n) ⟨.ofSubgroup H, rfl, h⟩

theorem residualGirth_mono : Monotone P.residualGirth := by
  intro n m h
  obtain ⟨H, he, hh⟩ := P.exists_residualGirth m
  exact (P.residualGirth_le H.toSubgroup fun g hg hl ↦ hh g hg (hl.trans h)).trans_eq he

theorem wordGrowth_le_residualGirth (r : ℕ) :
    P.wordGrowth r ≤ P.residualGirth (2 * r) := by
  obtain ⟨H, he, h⟩ := P.exists_residualGirth (2 * r)
  have hi := (P.injOn_quotient_iff H.toSubgroup r).mpr h
  rw [← he, Subgroup.index_eq_card, ← ncard_univ]
  exact ncard_le_ncard_of_injOn _ (fun _ _ ↦ mem_univ _) hi finite_univ

theorem residualGirth_compare [Finite κ] (Q : Generators G κ) :
    ∃ C : ℕ, 0 < C ∧ ∀ n, P.residualGirth n ≤ Q.residualGirth (C * n) := by
  obtain ⟨C, hc, h⟩ := P.exists_wordLength_comparison Q
  refine ⟨C, hc, fun n ↦ ?_⟩
  obtain ⟨H, he, hh⟩ := Q.exists_residualGirth (C * n)
  apply le_trans _ he.le
  exact P.residualGirth_le H.toSubgroup fun g hg hl ↦
    hh g hg ((h g).1.trans (Nat.mul_le_mul_left C hl))

end Generators

end Group
