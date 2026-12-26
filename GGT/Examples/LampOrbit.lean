/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.TwoLamps
public import GGT.Growth.LampSeparation
public import GGT.Presentation.RepeatedPeriod
import GGT.Growth.LampConjugacy

/-!
# A finite cursor orbit delays the first shortcut

**Sources.** Brieussel and Gournay,
[Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26), separate travel
and adjustment costs. Antolín and Ciobanu,
[Notation 4.7](https://pure.hw.ac.uk/ws/portalfiles/portal/24091400/AHRivin_26.pdf#page=9),
pass from cyclic geodesics to local geodesics in their powers. Here the period
adjusts one integer lamp and then takes the cursor around part of a finite orbit.
The whole orbit is a stationary word and determines the exact window threshold.
-/

@[expose] public section

namespace RestrictedWreath.LampOrbit

open Multiplicative

variable {Q κ : Type*} [Group Q] (B : Group.Generators Q κ)

local notation "D" => Multiplicative ℤ
local notation "P" => generators Int.unitStep B

/-- Make a positive unit adjustment, then follow the cursor word. -/
def period (u : List (κ × Bool)) : List ((Unit ⊕ κ) × Bool) :=
  (.inl (), true) :: TwoLamps.walk u

variable (u : List (κ × Bool))

@[simp] theorem length_period : (period u).length = u.length + 1 := by
  simp [period, TwoLamps.walk]

theorem wordProd_period :
    (P).wordProd (period u) = lamp D Q 1 (ofAdd 1) * move D Q (B.wordProd u) := by
  rw [period, ← List.singleton_append, Group.Generators.wordProd_append,
    TwoLamps.wordProd_walk]
  simp [generators, Int.unitStep]

theorem position_pow (m : ℕ) :
    (((P).wordProd (period u)) ^ m).val.right = B.wordProd u ^ m := by
  rw [← position_apply, map_pow, position_apply, wordProd_period]
  simp

private theorem lampCount_repeated (m : ℕ) :
    lampCount (List.replicate m (period u)).flatten = m := by
  have hu : lampCount (TwoLamps.walk u) = 0 := by
    induction u with
    | nil => rfl
    | cons a u ih => exact ih
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, lampCount_append, ih, period,
      lampCount, hu]
    omega

private theorem lamp_at [DecidableEq Q] (m : ℕ) (a : Q) :
    ((((P).wordProd (period u)) ^ m).val.left a).toAdd =
      ∑ i ∈ Finset.range m, if a = B.wordProd u ^ i then (1 : ℤ) else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Finset.sum_range_succ, ← ih]
    rw [Subgroup.coe_mul, RegularWreathProduct.mul_left, Pi.mul_apply, toAdd_mul,
      position_pow]
    congr 1
    rw [wordProd_period]
    by_cases h : a = B.wordProd u ^ m <;> simp [h, inv_mul_eq_one, Ne.symm]

/-- Every site of the orbit has received an adjustment. -/
theorem lit_pow {m i : ℕ} (hi : i < m) :
    (((P).wordProd (period u)) ^ m).val.left (B.wordProd u ^ i) ≠ 1 := by
  classical
  intro he
  have h := lamp_at B u m (B.wordProd u ^ i)
  rw [he, toAdd_one] at h
  have hp : 0 < ∑ j ∈ Finset.range m,
      if B.wordProd u ^ i = B.wordProd u ^ j then (1 : ℤ) else 0 := by
    apply Finset.sum_pos'
    · intro j hj
      split <;> decide
    · exact ⟨i, Finset.mem_range.mpr hi, by simp⟩
  exact (ne_of_lt hp) h

variable {u} {m : ℕ}

private theorem separated
    (hs : ∀ k : ℕ, 0 < k → k < m → u.length ≤ B.wordLength (B.wordProd u ^ k))
    {i j : ℕ} (hi : i < m) (hj : j < m) (hne : i ≠ j) :
    u.length ≤ B.wordLength ((B.wordProd u ^ i)⁻¹ * B.wordProd u ^ j) := by
  have hlt {a b : ℕ} (hab : a < b) (hb : b < m) :
      u.length ≤ B.wordLength ((B.wordProd u ^ a)⁻¹ * B.wordProd u ^ b) := by
    have he : B.wordProd u ^ b = B.wordProd u ^ a * B.wordProd u ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_of_le hab.le]
    rw [he, inv_mul_cancel_left]
    exact hs _ (by omega) (by omega)
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt h hj
  · rw [← B.wordLength_inv, mul_inv_rev, inv_inv]
    exact hlt h hi

variable (hm : 2 ≤ m) (hu : 0 < u.length) (hc : B.wordProd u ^ m = 1)
  (hs : ∀ k : ℕ, 0 < k → k < m → u.length ≤ B.wordLength (B.wordProd u ^ k))

include hm hu hc hs

/-- Visiting all powers and returning to the identity needs at least `m` full legs. -/
theorem isGeodesic_repeated :
    (P).IsGeodesic (List.replicate m (period u)).flatten := by
  classical
  let f : ℕ → Q := fun i ↦ B.wordProd u ^ i
  let s := (Finset.range m).image f
  have hcard : s.card = m := by
    refine (Finset.card_image_iff.mpr ?_).trans (Finset.card_range m)
    intro i hi j hj he
    by_contra hne
    have hd := separated B hs (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hne
    change f i = f j at he
    change u.length ≤ B.wordLength ((f i)⁻¹ * f j) at hd
    rw [he, inv_mul_cancel, B.wordLength_one] at hd
    omega
  have hsub : s ⊆ lampSites ((P).wordProd (period u) ^ m) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact (mem_lampSites _ _).mpr (lit_pow B u (Finset.mem_range.mp hi))
  have hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → u.length ≤ B.wordLength (a⁻¹ * b) := by
    intro a ha b hb hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    exact separated B hs (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (fun he ↦ hne (congrArg f he))
  have hpos := (position_pow B u m).trans hc
  have hl := lampMass_add_card_mul_le_wordLength B _ hpos hsub (by omega) hsep
  have hmass := (Finset.card_le_card hsub).trans (card_lampSites_le_lampMass _)
  refine le_antisymm ((P).wordLength_wordProd_le _) ?_
  rw [(P).wordProd_repeatedWord, List.length_repeatedWord, length_period, Nat.mul_succ]
  rw [hcard] at hl hmass
  omega

/-- Every rotation of the whole orbit is shortest. -/
theorem hasLocalPowers_repeated :
    (P).HasLocalPowers (m * (period u).length) (List.replicate m (period u)).flatten := by
  have hg := isGeodesic_repeated B hm hu hc hs
  rw [← List.length_repeatedWord]
  apply Group.Generators.IsConjugacyGeodesic.hasLocalPowers
  apply isConjugacyGeodesic_of_lit Int.unitStep B hg
  · rw [(P).wordProd_repeatedWord, position_pow, hc]
  · rw [(P).wordProd_repeatedWord]
    simpa using lit_pow B u (i := 0) (m := m) (by omega)

/-- Each repetition contributes one unit to the speed, independent of the length of the leg. -/
theorem stableWordLength_period :
    (P).stableWordLength ((P).wordProd (period u)) = 1 := by
  have hp : ((P).wordProd (List.replicate m (period u)).flatten).val.right = 1 := by
    rw [(P).wordProd_repeatedWord, position_pow, hc]
  have he := stableWordLength_eq_lampCount B (isGeodesic_repeated B hm hu hc hs) hp
  rw [(P).wordProd_repeatedWord, Group.Generators.stableWordLength_pow,
    lampCount_repeated] at he
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  exact mul_left_cancel₀ hm' (he.trans (mul_one _).symm)

/-- The first shortcut is exactly one letter after a complete cursor orbit.
The period itself is only one leg long. -/
theorem hasLocalPowers_iff (k : ℕ) :
    (P).HasLocalPowers k (period u) ↔ k ≤ m * (period u).length := by
  rw [← (P).hasLocalPowers_repeatedWord_iff _ (show 0 < m by omega)]
  constructor
  · intro h
    by_contra! hk
    let w := (List.replicate m (period u)).flatten
    have hlen : w.length = m * (period u).length := List.length_repeatedWord _ _
    have hp : ((P).wordProd w).val.right = 1 := by
      rw [show w = (List.replicate m (period u)).flatten from rfl,
        (P).wordProd_repeatedWord, position_pow, hc]
    have hr : (P).HasLocalPowers (w.length + 1) w :=
      fun n i j hij hj ht ↦ h n i j hij hj (ht.trans (by omega))
    have he := ((P).stableWordLength_eq_length_iff_all_windows w).mpr
      ((stationary_local_iff_all B hp).mp hr)
    rw [stableWordLength_eq_lampCount B (isGeodesic_repeated B hm hu hc hs) hp,
      lampCount_repeated, hlen, length_period, Nat.mul_succ] at he
    norm_cast at he
    have := Nat.mul_pos (show 0 < m by omega) hu
    omega
  · exact fun h n i j hij hj ht ↦ hasLocalPowers_repeated B hm hu hc hs n i j hij hj
      (ht.trans h)

end RestrictedWreath.LampOrbit
