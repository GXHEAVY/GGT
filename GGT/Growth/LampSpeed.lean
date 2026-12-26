/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.LampDeletion
public import GGT.Growth.LampScale
public import GGT.Growth.StableWordLength
public import Mathlib.Algebra.BigOperators.Finprod
import GGT.Growth.PowerConjugation

/-!
# Stable word length of stationary integer lamps

**Source.** Brieussel and Gournay, *Connectedness of spheres*,
[Proposition 6.1](https://arxiv.org/pdf/1606.02506#page=26)
separate the cost of the lamp settings from that of visiting their support.
Their section assumes both groups infinite and lamps without dead ends.
For integer lamps we use deletion and dilation to track the cost of powers
directly, without a finiteness assumption on the cursor generators.
-/

@[expose] public section

namespace RestrictedWreath

open Function Multiplicative Group

variable {Q κ : Type*} [Group Q] (B : Generators Q κ)

local notation "D" => Multiplicative ℤ
local notation "P" => generators Int.unitStep B

/-- Number of lamp adjustments, in either direction, in a signed word. -/
def lampCount : List ((Unit ⊕ κ) × Bool) → ℕ
  | [] => 0
  | (.inl _, _) :: w => lampCount w + 1
  | (.inr _, _) :: w => lampCount w

/-- Total absolute value of the integer configuration. -/
noncomputable def lampMass (x : RestrictedWreath D Q) : ℕ :=
  ∑ᶠ q, (x.val.left q).toAdd.natAbs

private theorem finite_mass (x : RestrictedWreath D Q) :
    HasFiniteSupport (fun q ↦ (x.val.left q).toAdd.natAbs) := by
  apply (show (mulSupport x.val.left).Finite from x.property).subset
  intro q h
  change (x.val.left q).toAdd.natAbs ≠ 0 at h
  exact fun he ↦ h (by rw [he]; rfl)

@[simp] theorem lampMass_one : lampMass (1 : RestrictedWreath D Q) = 0 := by
  simp [lampMass]

theorem lampMass_scale (n : ℤ) (x : RestrictedWreath D Q) :
    lampMass (scale n x) = n.natAbs * lampMass x := by
  simp only [lampMass, scale_left, toAdd_zpow, zsmul_eq_mul, Int.cast_id,
    Int.natAbs_mul, mul_finsum]

theorem lampMass_move_mul (q : Q) (x : RestrictedWreath D Q) :
    lampMass (move D Q q * x) = lampMass x := by
  simpa [lampMass] using finsum_comp_equiv (Equiv.mulLeft q⁻¹)
    (f := fun j ↦ (x.val.left j).toAdd.natAbs)

/-- Changing one coordinate changes the mass by exactly the change in its absolute value. -/
theorem lampMass_lamp_mul (q : Q) (d : D) (x : RestrictedWreath D Q) :
    lampMass (lamp D Q q d * x) + (x.val.left q).toAdd.natAbs =
      lampMass x + (d * x.val.left q).toAdd.natAbs := by
  classical
  let single (n : ℕ) (j : Q) := if j = q then n else 0
  have hs (n : ℕ) : HasFiniteSupport (single n) := by
    apply (Set.finite_singleton q).subset
    intro j hj
    exact of_not_not fun h ↦ hj (ite_eq_right h)
  have ht (n : ℕ) : (∑ᶠ j, single n j) = n := by
    rw [finsum_eq_single _ q (fun j hj ↦ ite_eq_right hj)]
    simp
  unfold lampMass
  rw [← ht (x.val.left q).toAdd.natAbs, ← ht (d * x.val.left q).toAdd.natAbs,
    ← finsum_add_distrib (finite_mass _) (hs _), ← finsum_add_distrib (finite_mass _) (hs _)]
  apply finsum_congr
  intro j
  by_cases h : j = q <;> simp [h, single, Nat.add_comm]

private theorem tail_geodesic {G ι : Type*} [Group G] {S : Generators G ι}
    {a : ι × Bool} {w : List (ι × Bool)} (hw : S.IsGeodesic (a :: w)) : S.IsGeodesic w := by
  have hu := S.wordLength_mul_le (S.wordProd [a]) (S.wordProd w)
  rw [← S.wordProd_append, List.singleton_append, hw.eq, List.length_cons] at hu
  have ha : S.wordLength (S.wordProd [a]) ≤ 1 := S.wordLength_wordProd_le _
  exact le_antisymm (S.wordLength_wordProd_le _) (by omega)

/-- In any shortest word every adjustment contributes to a final lamp setting. -/
theorem lampMass_wordProd {w : List ((Unit ⊕ κ) × Bool)} (hw : (P).IsGeodesic w) :
    lampMass ((P).wordProd w) = lampCount w := by
  induction w with
  | nil => simp [lampCount]
  | cons a w ih =>
    have ht := ih (tail_geodesic hw)
    obtain ⟨i | i, b⟩ := a
    · cases i
      have hs := isGeodesic_head_lamp_sign B b hw
      let d := if b then ofAdd (1 : ℤ) else ofAdd (-1 : ℤ)
      have he : (P).wordProd [(.inl (), b)] = lamp D Q 1 d := by
        cases b <;> simp [generators, Int.unitStep, d, ofAdd_neg]
      rw [lampCount, ← List.singleton_append, (P).wordProd_append, he]
      have h := lampMass_lamp_mul 1 d ((P).wordProd w)
      have ha : (d * ((P).wordProd w).val.left 1).toAdd.natAbs =
          (((P).wordProd w).val.left 1).toAdd.natAbs + 1 := by
        cases b <;> simp [d] at hs ⊢ <;> omega
      rw [ha] at h
      omega
    · have he : (P).wordProd [(.inr i, b)] =
          move D Q (cond b (B.val i) (B.val i)⁻¹) := by
        cases b <;> simp [generators]
      rw [lampCount, ← List.singleton_append, (P).wordProd_append, he, lampMass_move_mul, ht]

theorem lampMass_le_wordLength (x : RestrictedWreath D Q) :
    lampMass x ≤ (P).wordLength x := by
  obtain ⟨w, hw, rfl⟩ := (P).exists_isGeodesic x
  rw [lampMass_wordProd B hw, hw.eq]
  clear hw
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    obtain ⟨i | i, b⟩ := a <;> simp only [lampCount, List.length_cons] <;> omega

/-- Repeat each adjustment `n` times while traversing the original route once. -/
theorem wordLength_scale_wordProd_le (n : ℕ) (w : List ((Unit ⊕ κ) × Bool)) :
    (P).wordLength (scale (n : ℤ) ((P).wordProd w)) + lampCount w ≤
      n * lampCount w + w.length := by
  induction w with
  | nil => simp [lampCount]
  | cons a w ih =>
    have ha : (P).wordLength ((P).wordProd [a]) ≤ 1 := (P).wordLength_wordProd_le _
    have hu := (P).wordLength_mul_le (scale (n : ℤ) ((P).wordProd [a]))
      (scale (n : ℤ) ((P).wordProd w))
    rw [← map_mul, ← (P).wordProd_append, List.singleton_append] at hu
    obtain ⟨i | i, b⟩ := a
    · have he : scale (n : ℤ) ((P).wordProd [(.inl i, b)]) =
          ((P).wordProd [(.inl i, b)]) ^ n := by
        apply scale_eq_pow
        cases b <;> simp [generators]
      rw [he] at hu
      have hl := ((P).wordLength_pow_le _ n).trans (Nat.mul_le_mul_left n ha)
      rw [lampCount, List.length_cons, Nat.mul_succ]
      omega
    · have he : scale (n : ℤ) ((P).wordProd [(.inr i, b)]) = (P).wordProd [(.inr i, b)] := by
        cases b <;> simp [generators]
      rw [he] at hu
      rw [lampCount, List.length_cons]
      omega

theorem wordLength_scale_le (n : ℕ) (x : RestrictedWreath D Q) :
    (P).wordLength (scale (n : ℤ) x) + lampMass x ≤ n * lampMass x + (P).wordLength x := by
  obtain ⟨w, hw, rfl⟩ := (P).exists_isGeodesic x
  rw [lampMass_wordProd B hw, hw.eq]
  exact wordLength_scale_wordProd_le B n w

/-- Powers of a stationary configuration pay the full lamp cost at each repetition.
One complete tour gives a uniform upper error. -/
theorem stationary_power_bounds (x : RestrictedWreath D Q) (hx : x.val.right = 1) (n : ℕ) :
    n * lampMass x ≤ (P).wordLength (x ^ n) ∧
      (P).wordLength (x ^ n) ≤ n * lampMass x + (P).wordLength x := by
  rw [← scale_eq_pow hx]
  constructor
  · have h := lampMass_le_wordLength B (scale (n : ℤ) x)
    simpa [lampMass_scale] using h
  · exact le_trans (Nat.le_add_right _ _) (wordLength_scale_le B n x)

/-- In the kernel of the position map the stable word length is the ℓ¹ lamp norm. -/
theorem stableWordLength_eq_lampMass (x : RestrictedWreath D Q) (hx : x.val.right = 1) :
    (P).stableWordLength x = lampMass x := by
  apply le_antisymm
  · apply (P).stableWordLength_le _ (B := (P).wordLength x)
    intro n
    rw [mul_comm]
    exact_mod_cast (stationary_power_bounds B x hx n).2
  · apply (P).le_stableWordLength
    intro n
    rw [mul_comm]
    exact_mod_cast (stationary_power_bounds B x hx n).1

/-- Count either sign of adjustment in any shortest representative of a stationary
configuration. The answer is its stable length. -/
theorem stableWordLength_eq_lampCount {w : List ((Unit ⊕ κ) × Bool)}
    (hw : (P).IsGeodesic w) (hx : ((P).wordProd w).val.right = 1) :
    (P).stableWordLength ((P).wordProd w) = lampCount w := by
  rw [stableWordLength_eq_lampMass B _ hx, lampMass_wordProd B hw]

end RestrictedWreath
