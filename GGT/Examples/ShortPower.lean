/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Presentation.PeriodicWalk
public import GGT.Growth.Integers
import Mathlib.Tactic.FinCases

/-!
# A shortest power on the integer line

**Source.** Aubrun and Bitar, [Proposition 37, pp. 23–24][prop], use a
length-minimising power to construct a periodic walk. Here that power is unique
even among *all* positive powers, yet its fifth repetition admits a shortcut.
This example tests the geodesicity argument. The walk still avoids itself.

[prop]: https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p24/pdf#page=23
-/

@[expose] public section

open Multiplicative

namespace ShortPower

/-- The steps 1, 4, 5 with inverses allowed by the signed alphabet. -/
def steps : Group.Generators (Multiplicative ℤ) (Fin 3) where
  val i := ofAdd (if i = 0 then 1 else if i = 1 then 4 else 5)
  closure_eq_top := by
    apply top_unique
    rw [← Int.unitStep.closure_eq_top]
    apply Subgroup.closure_mono
    rintro _ ⟨_, rfl⟩
    exact ⟨0, rfl⟩

def g := ofAdd (2 : ℤ)

def four : List (Fin 3 × Bool) := [(1, true)]

theorem g_infinite : ¬ IsOfFinOrder g := by
  intro h
  obtain ⟨n, hn, he⟩ := h.exists_pow_eq_one
  have := congrArg toAdd he
  simp [g, ← ofAdd_nsmul] at this
  omega

theorem power_length_pos {n : ℕ} (hn : 0 < n) : 0 < steps.wordLength (g ^ n) := by
  apply Nat.pos_of_ne_zero
  intro he
  exact g_infinite (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, steps.wordLength_eq_zero_iff.mp he⟩)

/-- A step of size four is the only positive even letter. -/
theorem length_eq_one_iff {n : ℕ} (hn : 0 < n) :
    steps.wordLength (g ^ n) = 1 ↔ n = 2 := by
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := steps.exists_isGeodesic (g ^ n)
    have hl := hw.eq.symm.trans (congrArg steps.wordLength he) |>.trans h
    obtain ⟨⟨i, b⟩, rfl⟩ := List.length_eq_one_iff.mp hl
    have hm := congrArg toAdd he
    fin_cases i <;> cases b <;>
      simp [steps, g, ← ofAdd_nsmul] at hm <;> omega
  · rintro rfl
    exact le_antisymm (steps.wordLength_wordProd_le four) (power_length_pos hn)

theorem four_geodesic : steps.wordProd four = g ^ 2 ∧ steps.IsGeodesic four := by
  exact ⟨rfl, (length_eq_one_iff (by decide : 0 < 2)).mpr rfl⟩

/-- Four steps of five reach the same endpoint as five steps of four. -/
theorem five_copies_fail {w : List (Fin 3 × Bool)} (hw : steps.wordProd w = g ^ 2) :
    ¬ steps.IsGeodesic (List.replicate 5 w).flatten := by
  intro h
  have h₁ := steps.wordLength_wordProd_le w
  rw [hw, (length_eq_one_iff (by decide : 0 < 2)).mpr rfl] at h₁
  have h₂ : steps.wordLength ((g ^ 2) ^ 5) ≤ 4 :=
    steps.wordLength_wordProd_le [(2, true), (2, true), (2, true), (2, true)]
  have he := h.eq
  rw [steps.wordProd_repeatedWord, hw, List.length_repeatedWord] at he
  omega

/-- Repeating four never returns to an earlier vertex. -/
theorem four_injective : Function.Injective (fun n : ℤ => (steps.wordProd four) ^ n) := by
  intro m n he
  change ofAdd (4 : ℤ) ^ m = ofAdd (4 : ℤ) ^ n at he
  have := congrArg toAdd he
  simp [← ofAdd_zsmul] at this
  omega

private theorem displacement (w : List (Fin 3 × Bool)) :
    (steps.wordProd w).toAdd ≤ 5 * w.length := by
  induction w with
  | nil => simp
  | cons a l ih =>
    obtain ⟨i, b⟩ := a
    rw [steps.wordProd_cons, toAdd_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
    have : (cond b (steps.val i) (steps.val i)⁻¹).toAdd ≤ 5 := by
      fin_cases i <;> cases b <;> decide
    omega

/-- Five copies give the first failure. -/
theorem first_four_copies {n : ℕ} (hn : n ≤ 4) :
    steps.IsGeodesic (List.replicate n four).flatten := by
  apply le_antisymm (steps.wordLength_wordProd_le _)
  rw [steps.wordProd_repeatedWord, List.length_repeatedWord]
  change n * 1 ≤ steps.wordLength (ofAdd (4 : ℤ) ^ n)
  obtain ⟨w, hw, he⟩ := steps.exists_isGeodesic (ofAdd (4 : ℤ) ^ n)
  rw [← he, hw.eq]
  have h := displacement w
  rw [he, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul] at h
  omega

/-- The same generating family has a periodic geodesic using only steps of five. -/
theorem five_periodic (k : ℕ) : steps.HasLocalPowers k [(2, true)] := by
  suffices ∀ n : ℕ, steps.IsGeodesic (List.replicate n [(2, true)]).flatten from
    (steps.stableWordLength_eq_length_iff_all_windows _).mp
      ((steps.stableWordLength_eq_length_iff _).mpr this) k
  intro n
  apply le_antisymm (steps.wordLength_wordProd_le _)
  rw [steps.wordProd_repeatedWord, List.length_repeatedWord]
  change n * 1 ≤ steps.wordLength (ofAdd (5 : ℤ) ^ n)
  obtain ⟨w, hw, he⟩ := steps.exists_isGeodesic (ofAdd (5 : ℤ) ^ n)
  rw [← he, hw.eq]
  have h := displacement w
  rw [he, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul] at h
  omega

theorem four_selfAvoiding : steps.IsSelfAvoidingPeriod four := by
  apply steps.selfAvoidingPeriod_of_minimal_conjugate_powers (by decide)
  intro n hn x hx
  obtain ⟨y, hy⟩ := isConj_iff.mp hx
  rw [mul_comm y, mul_assoc, mul_inv_cancel, mul_one] at hy
  rw [← hy, four_geodesic.1, ← pow_mul]
  exact power_length_pos (Nat.mul_pos (by decide) hn)

end ShortPower
