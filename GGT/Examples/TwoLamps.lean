/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.LampWindows
public import GGT.Growth.LampPowers
public import GGT.Growth.LampSeparation
import GGT.Growth.UnitStepLength
import GGT.Growth.LampConjugacy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two integer lamps along a shortest path

**Source.** Brieussel and Gournay, *Connectedness of spheres in Cayley graphs*,
[§6, Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26)
separate travel and adjustment costs. We use two unit adjustments a distance
`d` apart. All windows of one period are shortest, even though the ratio of
stable length to period length is only `1 / (d + 1)`.
-/

@[expose] public section

namespace RestrictedWreath.TwoLamps

open Multiplicative

variable {Q κ : Type*} [Group Q] (B : Group.Generators Q κ)

local notation "D" => Multiplicative ℤ
local notation "P" => generators Int.unitStep B

/-- Follow the cursor word without changing any lamps. -/
def walk (u : List (κ × Bool)) : List ((Unit ⊕ κ) × Bool) :=
  u.map fun a ↦ (Sum.inr a.1, a.2)

/-- Adjust, follow the path, adjust, then retrace the path. -/
def period (u : List (κ × Bool)) : List ((Unit ⊕ κ) × Bool) :=
  [(.inl (), true)] ++ walk u ++ [(.inl (), true)] ++ walk (FreeGroup.invRev u)

variable (u : List (κ × Bool))

@[simp] theorem length_period : (period u).length = 2 + 2 * u.length := by
  simp [period, walk]
  omega

theorem wordProd_walk : (P).wordProd (walk u) = move D Q (B.wordProd u) := by
  induction u with
  | nil => simp [walk]
  | cons a u ih =>
    obtain ⟨i, b⟩ := a
    change (P).wordProd ((Sum.inr i, b) :: walk u) = _
    rw [Group.Generators.wordProd_cons, ih]
    cases b <;> simp [Group.Generators.wordProd_cons, generators]

theorem wordProd_period :
    (P).wordProd (period u) = lamp D Q 1 (ofAdd 1) * lamp D Q (B.wordProd u) (ofAdd 1) := by
  have ha : (P).wordProd [(.inl (), true)] = lamp D Q 1 (ofAdd 1) := by
    simp [generators, Int.unitStep]
  rw [period, (P).wordProd_append, (P).wordProd_append, (P).wordProd_append,
    wordProd_walk, wordProd_walk, B.wordProd_invRev, map_inv, ha,
    mul_assoc, mul_assoc, ← mul_assoc (move _ _ _), move_lamp, mul_one]

@[simp] theorem position_period : ((P).wordProd (period u)).val.right = 1 := by
  simp [wordProd_period]

theorem lit_start : ((P).wordProd (period u)).val.left 1 ≠ 1 := by
  classical
  rw [wordProd_period]
  by_cases h : B.wordProd u = 1 <;> simp [h, Ne.symm, ← ofAdd_add]

theorem lit_end : ((P).wordProd (period u)).val.left (B.wordProd u) ≠ 1 := by
  classical
  rw [wordProd_period]
  by_cases h : B.wordProd u = 1 <;> simp [h, ← ofAdd_add]

@[simp] theorem lampMass_period : lampMass ((P).wordProd (period u)) = 2 := by
  classical
  rw [wordProd_period]
  have hs (q : Q) : lampMass (lamp D Q q (ofAdd 1)) = 1 := by
    simpa using lampMass_lamp_mul q (ofAdd 1) (1 : RestrictedWreath D Q)
  have h := lampMass_lamp_mul 1 (ofAdd 1) (lamp D Q (B.wordProd u) (ofAdd 1))
  rw [hs] at h
  by_cases he : 1 = B.wordProd u <;> simp [he] at h ⊢ <;> omega

@[simp] theorem stableWordLength_period :
    (P).stableWordLength ((P).wordProd (period u)) = 2 := by
  rw [stableWordLength_eq_lampMass B _ (position_period B u), lampMass_period]
  norm_num

variable {u}

theorem isGeodesic_period (hu : B.IsGeodesic u) : (P).IsGeodesic (period u) := by
  refine le_antisymm ((P).wordLength_wordProd_le _) ?_
  have h := lampMass_add_roundTrip_le_wordLength B _ (position_period B u) (lit_end B u)
  rwa [lampMass_period, hu.eq, ← length_period] at h

theorem wordLength_pow_period (hu : B.IsGeodesic u) (n : ℕ) :
    (P).wordLength ((P).wordProd (period u) ^ (n + 1)) = 2 * (n + 1) + 2 * u.length := by
  rw [wordLength_pow_succ B _ (position_period B u), lampMass_period,
    (isGeodesic_period B hu).eq, length_period]
  omega

/-- Every rotation of this period is shortest. -/
theorem hasLocalPowers_period (hu : B.IsGeodesic u) :
    (P).HasLocalPowers (period u).length (period u) := by
  exact (isConjugacyGeodesic_of_lit Int.unitStep B (isGeodesic_period B hu)
    (position_period B u) (lit_start B u)).hasLocalPowers

/-- Exactly two starting positions still work when the window is one letter longer. -/
theorem card_geodesicOffsets_period (hu : B.IsGeodesic u) :
    ((P).geodesicOffsets ((period u).length + 1) (period u)).card = 2 := by
  have h := stableWordLength_eq_card_geodesicOffsets B
    (hasLocalPowers_period B hu) (position_period B u)
  rw [stableWordLength_period] at h
  exact_mod_cast h.symm

/-- For distinct lamps the first failing window is one letter longer than a period. -/
theorem hasLocalPowers_iff (hu : B.IsGeodesic u) (hne : 0 < u.length) (k : ℕ) :
    (P).HasLocalPowers k (period u) ↔ k ≤ (period u).length := by
  constructor
  · intro h
    by_contra! hk
    have he : (P).HasLocalPowers ((period u).length + 1) (period u) :=
      fun m i j hij hj ht ↦ h m i j hij hj (ht.trans hk)
    have hc := card_geodesicOffsets_period B hu
    rw [((P).geodesicOffsets_eq_range_iff _ _).mpr he, Finset.card_range, length_period] at hc
    omega
  · exact fun h m i j hij hj ht ↦ hasLocalPowers_period B hu m i j hij hj (ht.trans h)

/-- The speed relative to the period length depends only on the length of the path. -/
theorem stableRatio (u : List (κ × Bool)) :
    (P).stableWordLength ((P).wordProd (period u)) / (period u).length =
      1 / ((u.length : ℝ) + 1) := by
  rw [stableWordLength_period, length_period]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The period `a t^d a t^(-d)` with cursor on the integer line. -/
def line (d : ℕ) : List ((Unit ⊕ Unit) × Bool) := period (List.replicate d ((), true))

local notation "S" => generators Int.unitStep Int.unitStep

theorem isGeodesic_steps (d : ℕ) : Int.unitStep.IsGeodesic (List.replicate d ((), true)) := by
  have hp : Int.unitStep.wordProd (List.replicate d ((), true)) = ofAdd (d : ℤ) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [List.replicate_succ, Group.Generators.wordProd_cons, ih]
      simp [Int.unitStep, ← ofAdd_add, add_comm]
  simp [Group.Generators.IsGeodesic, hp, Int.unitStep_length]

theorem line_windows {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (S).HasLocalPowers k (line d) ↔ k ≤ 2 + 2 * d := by
  simpa [line] using hasLocalPowers_iff Int.unitStep (isGeodesic_steps d) (by simpa) k

theorem line_ratio (d : ℕ) :
    (S).stableWordLength ((S).wordProd (line d)) / (line d).length = 1 / ((d : ℝ) + 1) := by
  simpa [line] using stableRatio Int.unitStep (List.replicate d ((), true))

/-- A single generating family admits full-period tests with arbitrarily small speed ratio. -/
theorem exists_small_ratio {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ (S).HasLocalPowers (line d).length (line d) ∧
      (S).stableWordLength ((S).wordProd (line d)) / (line d).length < ε := by
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / ε)
  have hd' : 0 < (d : ℝ) := lt_trans (by positivity) hd
  refine ⟨d, by exact_mod_cast hd', hasLocalPowers_period Int.unitStep
    (isGeodesic_steps d), ?_⟩
  rw [line_ratio, div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hd
  linarith

/-- The two displayed positions exhaust the lit sites, allowing coincidence. -/
theorem lampSites_period [DecidableEq Q] (u : List (κ × Bool)) :
    lampSites ((P).wordProd (period u)) = {1, B.wordProd u} := by
  ext q
  rw [mem_lampSites, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_contra! hn
    simp [wordProd_period, hn.1, hn.2] at h
  · rintro (rfl | rfl)
    · exact lit_start B u
    · exact lit_end B u

theorem diameter_period (hu : B.IsGeodesic u) :
    ∀ a ∈ lampSites ((P).wordProd (period u)), ∀ b ∈ lampSites ((P).wordProd (period u)),
      B.wordLength (a⁻¹ * b) ≤ u.length := by
  classical
  simp [lampSites_period, hu.eq]

/-- Any shortest cursor path gives equality in the diameter inequality. -/
theorem diameter_equality (u : List (κ × Bool)) :
    ((period u).length : ℝ) =
      (P).stableWordLength ((P).wordProd (period u)) * (u.length + 1 : ℝ) := by
  rw [stableWordLength_period, length_period]
  push_cast
  ring

end RestrictedWreath.TwoLamps
