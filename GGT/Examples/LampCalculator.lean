/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.LampLine
public import GGT.Growth.LampSpan
public import Std.Data.HashMap.Lemmas

/-!
# Calculating speed and recognising conjugacy geodesics on the line

**Source.** Mercier, [Corollary 3.2 and Example 3.2.1](https://arxiv.org/pdf/1610.07868#page=9)
compute conjugacy length from a walk and coset products. Here a hash table records
the signed sums along the walk. Modulo zero the keys are the actual coordinates.
The implementation uses no search through words or conjugates.
-/

@[expose] public section

namespace RestrictedWreath.LampCalculator

open Multiplicative

local notation "D" => Multiplicative ℤ
local notation "P" => generators Int.unitStep Int.unitStep
local notation "Word" => List ((Unit ⊕ Unit) × Bool)

/-- The true sign contributes one and the false sign contributes minus one. -/
def sign (b : Bool) : ℤ := if b then 1 else -1

/-- Read the movement letters from any initial position. -/
def advance : Word → ℤ → ℤ
  | [], p => p
  | (.inl _, _) :: w, p => advance w p
  | (.inr _, b) :: w, p => advance w (p + sign b)

/-- Signed displacement of the cursor. -/
def drift (w : Word) : ℤ := advance w 0

/-- Accumulate signed contributions in the table, beginning at the given cursor. -/
def scan (d : ℤ) : Word → ℤ → Std.HashMap ℤ ℤ → Std.HashMap ℤ ℤ
  | [], _, m => m
  | (.inl _, b) :: w, p, m =>
    let i := p % d
    scan d w p (m.insert i (m.getD i 0 + sign b))
  | (.inr _, b) :: w, p, m => scan d w (p + sign b) m

/-- Sum the signed adjustments by residue. Read absent keys as zero. -/
def totals (d : ℤ) (w : Word) : Std.HashMap ℤ ℤ := scan d w 0 ∅

variable (w : Word)

private theorem advance_eq (p : ℤ) : advance w p = p + Cursor.displacement w := by
  induction w generalizing p with
  | nil => simp [advance]
  | cons a w ih =>
    obtain ⟨i | i, b⟩ := a <;> cases i
    · simp [advance, ih]
    · change advance (Cursor.step b :: w) p = p + Cursor.displacement (Cursor.step b :: w)
      rw [Cursor.displacement_step]
      simp [advance, Cursor.step, sign, ih, add_assoc]

theorem drift_eq : drift w = ((P).wordProd w).val.right.toAdd := by
  rw [drift, advance_eq, zero_add, Cursor.displacement]

private theorem residueSum_move (x : RestrictedWreath D D) (d p r : ℤ) :
    residueSum (move D D (ofAdd p) * x) d (r % d) =
      residueSum x d ((r - p) % d) := by
  unfold residueSum
  rw [← finsum_comp_equiv (Equiv.mulLeft (ofAdd p))]
  apply finsum_congr
  intro i
  have he : (p + i.toAdd) % d = r % d ↔ i.toAdd % d = (r - p) % d := by
    change p + i.toAdd ≡ r [ZMOD d] ↔ i.toAdd ≡ r - p [ZMOD d]
    constructor
    · intro h
      apply Int.ModEq.add_left_cancel' p
      rwa [add_sub_cancel]
    · intro h
      simpa using h.add_left p
  simp [he]

private theorem lamp_letter (b : Bool) :
    (P).wordProd [(.inl (), b)] = lamp D D 1 (ofAdd (sign b)) := by
  cases b <;> simp [generators, Int.unitStep, sign, ofAdd_neg]

private theorem step_letter (b : Bool) :
    (P).wordProd [(.inr (), b)] = move D D (ofAdd (sign b)) := by
  cases b <;> simp [generators, Int.unitStep, sign, ofAdd_neg]

private theorem scan_eq (d r p : ℤ) (m : Std.HashMap ℤ ℤ) :
    (scan d w p m).getD ((p + r) % d) 0 =
      m.getD ((p + r) % d) 0 + residueSum ((P).wordProd w) d (r % d) := by
  induction w generalizing p r m with
  | nil => simp [scan, residueSum]
  | cons a w ih =>
    obtain ⟨i | i, b⟩ := a <;> cases i
    · rw [scan, ih, Std.HashMap.getD_insert, ← List.singleton_append, (P).wordProd_append,
        lamp_letter, residueSum_lamp_mul]
      have he : p % d = (p + r) % d ↔ 0 = r % d := by
        constructor
        · intro h
          have h' : p + 0 ≡ p + r [ZMOD d] := by rwa [add_zero]
          simpa [Int.ModEq] using h'.add_left_cancel' p
        · intro h
          have h' : 0 ≡ r [ZMOD d] := by simpa [Int.ModEq] using h
          simpa only [add_zero, Int.ModEq] using h'.add_left p
      by_cases hr : 0 = r % d
      · simp [he.mpr hr, ← hr, add_assoc]
      · simp [mt he.mp hr, hr]
    · rw [scan, ← List.singleton_append, (P).wordProd_append, step_letter, residueSum_move]
      simpa [← add_assoc] using ih (r - sign b) (p + sign b) m

theorem totals_eq (d r : ℤ) :
    (totals d w).getD (r % d) 0 = residueSum ((P).wordProd w) d (r % d) := by
  simpa [totals] using scan_eq w d r 0 ∅

/-- With modulus zero the table holds the final value of each individual lamp. -/
theorem totals_zero_eq (r : ℤ) :
    (totals 0 w).getD r 0 = (((P).wordProd w).val.left (ofAdd r)).toAdd := by
  have hz := totals_eq w 0 r
  rw [Int.emod_zero] at hz
  rw [hz, residueSum, finsum_eq_single _ (ofAdd r)]
  · simp
  · intro i hi
    rw [Int.emod_zero, ite_eq_right]
    exact fun he ↦ hi (toAdd.injective he)

/-- Sites with nonzero final lamps, found within one word length of the origin. -/
def sites : Finset ℤ :=
  let m := totals 0 w
  (Finset.Icc (-(w.length : ℤ)) w.length).filter fun i ↦ m.getD i 0 ≠ 0

theorem mem_sites (i : ℤ) : i ∈ sites w ↔ ((P).wordProd w).val.left (ofAdd i) ≠ 1 := by
  rw [sites, Finset.mem_filter, totals_zero_eq]
  constructor
  · intro h he
    exact h.2 (by rw [he]; rfl)
  · intro h
    refine ⟨?_, fun he ↦ h (toAdd.injective he)⟩
    have hu := lampMass_add_via_le_wordLength Int.unitStep ((P).wordProd w) h
    have hv := (P).wordLength_wordProd_le w
    rw [Int.unitStep_length, toAdd_ofAdd] at hu
    rw [Finset.mem_Icc]
    omega

private theorem sum_sites :
    (∑ i ∈ sites w, (totals 0 w |>.getD i 0).natAbs) = lampMass ((P).wordProd w) := by
  simp only [totals_zero_eq, lampMass]
  symm
  rw [← finsum_comp_equiv (ofAdd : ℤ ≃ D)]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  exact (mem_sites w i).mpr fun he ↦ hi (by simp [he])

/-- Evaluate the integer stable speed. For a stationary cursor use all actual sites.
For a moving cursor the relevant positions form a fundamental interval. -/
def speed : ℕ :=
  let d := drift w
  let m := totals d w
  let s := if d = 0 then Finset.Icc (-(w.length : ℤ)) w.length else Finset.Ico 0 |d|
  d.natAbs + ∑ r ∈ s, (m.getD r 0).natAbs

private theorem speed_of_stationary (h : drift w = 0) :
    speed w = lampMass ((P).wordProd w) := by
  rw [← sum_sites]
  simp only [speed, h, ↓reduceIte, Int.natAbs_zero, zero_add, sites]
  symm
  apply Finset.sum_filter_of_ne
  intro i _ hn he
  exact hn (by rw [he]; rfl)

/-- Correctness for every signed word, including words that are far from shortest. -/
theorem speed_eq : (speed w : ℝ) = (P).stableWordLength ((P).wordProd w) := by
  by_cases h : drift w = 0
  · have hx : ((P).wordProd w).val.right = 1 := toAdd.injective ((drift_eq w).symm.trans h)
    rw [speed_of_stationary w h, stableWordLength_eq_lampMass Int.unitStep _ hx]
  rw [stableWordLength_eq_residueSum _ (drift_eq w).symm h]
  simp only [speed, ite_eq_right h]
  congr 2
  apply Finset.sum_congr rfl
  intro r hr
  have he : r % drift w = r := by
    rw [← Int.emod_abs]
    exact Int.emod_eq_of_lt (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2
  rw [← he, totals_eq]

/-- The least length of a representative of the input's conjugacy class. -/
def conjugacyLength : ℕ :=
  if drift w = 0 then speed w + 2 * lampSpan (sites w) else speed w

theorem conjugacyLength_isLeast :
    IsLeast (Set.range fun z ↦ (P).wordLength (z * (P).wordProd w * z⁻¹))
      (conjugacyLength w) := by
  by_cases h : drift w = 0
  · have hx : ((P).wordProd w).val.right = 1 := toAdd.injective ((drift_eq w).symm.trans h)
    rw [conjugacyLength, ite_eq_left h, speed_of_stationary w h]
    exact isLeast_conjugate_wordLength hx _ (mem_sites w)
  rw [conjugacyLength, ite_eq_right h]
  obtain ⟨y, hy, he, _⟩ := exists_isConj_attains _ (drift_eq w).symm h
  rw [← speed_eq] at he
  constructor
  · obtain ⟨z, rfl⟩ := isConj_iff.mp hy
    exact ⟨z, Nat.cast_injective (R := ℝ) he.symm⟩
  · rintro _ ⟨z, rfl⟩
    have hl := (P).stableWordLength_le_length (z * (P).wordProd w * z⁻¹)
    rw [(P).stableWordLength_conj, ← speed_eq] at hl
    exact_mod_cast hl

/-- Decide cyclic geodesicity without generating rotations. -/
def cyclic : Bool := decide (conjugacyLength w = w.length)

/-- Decide whether every repetition is shortest. -/
def straight : Bool := decide (speed w = w.length)

theorem cyclic_iff_conjugacy : cyclic w = true ↔ (P).IsConjugacyGeodesic w := by
  rw [cyclic, decide_eq_true_eq]
  constructor
  · intro h z
    rw [← h]
    exact (conjugacyLength_isLeast w).2 (Set.mem_range_self z)
  · intro h
    obtain ⟨z, hz⟩ := (conjugacyLength_isLeast w).1
    rw [← hz]
    have hu := (conjugacyLength_isLeast w).2 (Set.mem_range_self 1)
    simp only [one_mul, inv_one, mul_one, ← hz] at hu
    exact le_antisymm (hu.trans ((P).wordLength_wordProd_le _)) (h z)

theorem cyclic_iff : cyclic w = true ↔ (P).HasLocalPowers w.length w := by
  rw [line_cyclic_iff_conjugacy, cyclic_iff_conjugacy]

theorem straight_iff : straight w = true ↔ ∀ k, (P).HasLocalPowers k w := by
  rw [straight, decide_eq_true_eq, ← (P).stableWordLength_eq_length_iff_all_windows, ← speed_eq]
  exact Nat.cast_inj.symm

end RestrictedWreath.LampCalculator
