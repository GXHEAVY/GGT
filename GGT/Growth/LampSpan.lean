/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.LampDrift

/-!
# Closed lamp tours based at the leftmost site

**Sources.** Mercier, [Corollary 3.2](https://arxiv.org/pdf/1610.07868#page=9),
minimises travel and lamp costs up to conjugacy. Brieussel and Gournay,
[Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26), separate these costs
for ordinary word length. On the line a shortest closed tour through the
support travels twice its span when it starts at the leftmost site.
-/

@[expose] public section

namespace RestrictedWreath

open Multiplicative

local notation "D" => Multiplicative ℤ
local notation "W" => RestrictedWreath D D
local notation "P" => generators Int.unitStep Int.unitStep

/-- A stationary configuration supported between zero and n can be set in one round trip. -/
theorem wordLength_le_roundTrip {x : W} (hx : x.val.right = 1) (n : ℕ)
    (h : ∀ i : D, x.val.left i ≠ 1 → 0 ≤ i.toAdd ∧ i.toAdd ≤ n) :
    (P).wordLength x ≤ lampMass x + 2 * n := by
  let q := ofAdd (n : ℤ)
  let a := x.val.left q
  let m := move D D q
  let y := lamp D D q a⁻¹ * x * m
  have hy : y.val.right.toAdd = n := by simp [y, m, q, hx]
  have hs : InLampInterval y 0 n := by
    intro i hi
    have he : i ≠ q := by
      intro he
      subst i
      simp [y, m, a] at hi
    have hu : x.val.left i ≠ 1 := by simpa [y, m, he] using hi
    have hn : i.toAdd ≠ (n : ℤ) := fun e ↦ he (toAdd.injective e)
    have hb := h i hu
    omega
  have hm : lampMass y + a.toAdd.natAbs = lampMass x := by
    simpa [y, m, a, lampMass] using lampMass_lamp_mul q a⁻¹ x
  have he : y * lamp D D 1 a * m⁻¹ = x := by
    have ht : m * lamp D D 1 a * m⁻¹ = lamp D D q a := by
      simp [m, move_lamp]
    rw [mul_assoc] at ht
    rw [show y = lamp D D q a⁻¹ * x * m from rfl, mul_assoc, mul_assoc, ht,
      lamp_mul_of_stationary hx q a⁻¹, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have h₁ := (P).wordLength_mul_le y (lamp D D 1 a)
  have h₂ := (P).wordLength_mul_le (y * lamp D D 1 a) m⁻¹
  have h₃ : (P).wordLength m ≤ n := by
    simpa [m, q, Int.unitStep_length] using length_move Int.unitStep Int.unitStep q
  have h₄ := (length_lamp Int.unitStep Int.unitStep a).trans_eq (Int.unitStep_length a)
  rw [he, (P).wordLength_inv] at h₂
  rw [hs.wordLength_eq hy] at h₁
  omega

/-- Distance between the two extreme sites, with span zero for the empty configuration. -/
def lampSpan (s : Finset ℤ) : ℕ :=
  if h : s.Nonempty then (s.max' h - s.min' h).toNat else 0

/-- Minimum word length in a stationary conjugacy class, using the finite set of lit sites. -/
theorem isLeast_conjugate_wordLength {x : W} (hx : x.val.right = 1) (s : Finset ℤ)
    (hs : ∀ i : ℤ, i ∈ s ↔ x.val.left (ofAdd i) ≠ 1) :
    IsLeast (Set.range fun z : W ↦ (P).wordLength (z * x * z⁻¹))
      (lampMass x + 2 * lampSpan s) := by
  by_cases h : s.Nonempty
  · let a := s.min' h
    let b := s.max' h
    let n := (b - a).toNat
    have hab : a ≤ b := Finset.min'_le _ _ (Finset.max'_mem s h)
    have hn : (n : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
    let m := move D D (ofAdd (-a))
    let y := m * x * m⁻¹
    have hy : y.val.right = 1 := by simp [y, hx]
    have he (i : D) : y.val.left i ≠ 1 ↔ a + i.toAdd ∈ s := by
      rw [hs, show y = m * x * m⁻¹ from rfl, conj_left_of_stationary hx]
      simp [m, ofAdd_add]
    have hb (i : D) (hi : y.val.left i ≠ 1) : 0 ≤ i.toAdd ∧ i.toAdd ≤ n := by
      have h₁ : a ≤ a + i.toAdd := Finset.min'_le _ _ ((he i).mp hi)
      have h₂ : a + i.toAdd ≤ b := Finset.le_max' _ _ ((he i).mp hi)
      omega
    have h₀ : y.val.left 1 ≠ 1 := by
      rw [he, toAdd_one, add_zero]
      exact Finset.min'_mem s h
    have h₁ : y.val.left (ofAdd (n : ℤ)) ≠ 1 := by
      rw [he, toAdd_ofAdd, hn, add_sub_cancel]
      exact Finset.max'_mem s h
    have hm : lampMass y = lampMass x := by
      simpa [lampMass, y, m] using lampMass_move_mul (ofAdd (-a)) x
    have hp : (P).wordLength y = lampMass x + 2 * lampSpan s := by
      rw [← hm, show lampSpan s = n by simp [lampSpan, h, n, a, b]]
      apply le_antisymm (wordLength_le_roundTrip hy n hb)
      simpa [Int.unitStep_length] using lampMass_add_roundTrip_le_wordLength Int.unitStep y hy h₁
    refine ⟨⟨m, hp⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [← hp]
    have hl := wordLength_le_conj_of_lit Int.unitStep Int.unitStep hy h₀ (z * m⁻¹)
    simpa only [y, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using hl
  · have he : x = 1 := by
      apply Subtype.ext
      ext i
      · by_contra hi
        exact h ⟨i.toAdd, (hs _).mpr hi⟩
      · exact hx
    refine ⟨⟨1, ?_⟩, ?_⟩
    · simp [he, lampSpan, h]
    · intro z _
      simp [he, lampSpan, h]

end RestrictedWreath
