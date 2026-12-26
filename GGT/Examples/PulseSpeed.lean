/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Examples.DelayedTrace
public import GGT.Presentation.StablePowers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exact metric cost of a pulse

**Source.** Brieussel and Zheng,
[§2.1](https://archive.ymsc.tsinghua.edu.cn/pacm_download/21/12007-annals.2021.193.1.1_Radom_walks.pdf#page=11)
place two switches at different offsets. Our potential estimates the cost
of producing a rotation at one site, after lifting its index to the integers.
-/

@[expose] public section

namespace DelayedCursor

open RestrictedWreath DihedralGroup Multiplicative

def potential (n : ℕ) (i : ℤ) (v : Mark) : ℤ :=
  2 * ((n : ℤ) + 1) * v.2 + if v.1 then i - (n + 1) else n - i

theorem potential_bounds (n : ℕ) (w : Word) (i : ℤ) :
    -(w.length : ℤ) + n - i + offset w ≤ potential n i (scan w i (i - n)) ∧
    potential n i (scan w i (i - n)) ≤ (w.length : ℤ) + n - i + offset w := by
  induction w generalizing i with
  | nil => simp [scan, offset, potential]
  | cons a w ih =>
    obtain ⟨a, b⟩ := a
    fin_cases a
    · cases b
      · have h := ih (i + 1)
        rw [show i + 1 - n = i - n + 1 by omega] at h
        cases he : scan w (i + 1) (i - n + 1) with
        | mk parity z =>
          cases parity <;> simp [potential, scan, offset, he] at h ⊢ <;> omega
      · have h := ih (i - 1)
        rw [show i - 1 - n = i - n - 1 by omega] at h
        cases he : scan w (i - 1) (i - n - 1) with
        | mk parity z =>
          cases parity <;> simp [potential, scan, offset, he] at h ⊢ <;> omega
    · by_cases hi : i = 0
      · subst i
        have h := ih 0
        cases he : scan w 0 (-(n : ℤ)) with
        | mk parity z =>
          cases parity <;>
            simp [potential, scan, offset, he, reflect, mul_add, mul_sub] at h ⊢ <;> omega
      · have h := ih i
        simp [scan, offset, hi]
        omega
    · by_cases hi : i = n
      · subst i
        have h := ih n
        cases he : scan w n 0 with
        | mk parity z =>
          cases parity <;> simp [potential, scan, offset, he, reflect] at h ⊢ <;> omega
      · have h := ih i
        simp [scan, offset, sub_eq_zero, hi]
        omega

variable (p : ℕ → ℕ) (n k : ℕ)
local notation "C" => generators p

private theorem pulse_pow_site :
    ((pulse p n ^ k).val n) =
      lamp _ _ (ofAdd (n : ℤ)) (r ((2 * k : ℕ) : ZMod (2 * p n))) := by
  change (pulse p n).val n ^ k = _
  rw [pulse_eq_single, Pi.mulSingle_eq_same, ← map_pow, ← pow_mul, r_pow, one_mul]

theorem pulse_pow_length (hp : p n = 0 ∨ 2 * k ≤ p n) :
    (C).wordLength (pulse p n ^ k) = k * (4 * n + 4) := by
  refine le_antisymm (((C).wordLength_pow_le _ _).trans
    (Nat.mul_le_mul_left k (pulse_length p n))) ?_
  obtain ⟨w, hw, he⟩ := (C).exists_isGeodesic (pulse p n ^ k)
  have ho := offset_eq p w n
  rw [he, pulse_pow_site, lamp_right] at ho
  have ho' : offset w = 0 := by simpa using ho.symm
  have hs := scan_eq p w n (n : ℤ)
  rw [he, pulse_pow_site, lamp_left, ite_eq_left rfl] at hs
  have hb := potential_bounds n w n
  rw [ho'] at hb
  generalize scan w n ((n : ℤ) - n) = v at hb hs
  obtain ⟨b, z⟩ := v
  cases b
  · simp only [decode, Bool.false_eq_true, ↓reduceIte, r.injEq] at hs
    have hd : ((2 * p n : ℕ) : ℤ) ∣ z - ↑(2 * k : ℕ) := by
      rw [← CharP.intCast_eq_zero_iff (ZMod (2 * p n)), Int.cast_sub,
        Int.cast_natCast, ← hs, sub_self]
    have hz : 2 * k ≤ z.natAbs := by
      rcases hp with hp | hp
      · rw [hp, mul_zero, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at hd
        omega
      · by_contra! h
        have := Int.natAbs_le_of_dvd_ne_zero hd (by omega)
        omega
    rw [← he, hw.eq]
    have hle : (2 * ((n : ℤ) + 1) * z).natAbs ≤ w.length := by
      simp [potential] at hb
      omega
    rw [Int.natAbs_mul, show (2 * ((n : ℤ) + 1)).natAbs = 2 * (n + 1) by omega] at hle
    calc
      _ = 2 * (n + 1) * (2 * k) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hz).trans hle
  · simp [decode] at hs

theorem pulse_pow_length_mod (hp : p n ≠ 0) :
    (C).wordLength (pulse p n ^ k) =
      min (k % p n) (p n - k % p n) * (4 * n + 4) := by
  have hm := Nat.mod_lt k (Nat.pos_of_ne_zero hp)
  have he : pulse p n ^ (k % p n) = pulse p n ^ k := by
    rw [← orderOf_pulse p n, pow_mod_orderOf]
  rw [← he]
  by_cases h : 2 * (k % p n) ≤ p n
  · rw [min_eq_left (by omega), pulse_pow_length p n _ (Or.inr h)]
  · have hh : pulse p n ^ (p n - k % p n) = (pulse p n ^ (k % p n))⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv, ← pow_add, Nat.sub_add_cancel hm.le,
        ← orderOf_pulse p n, pow_orderOf_eq_one]
    rw [min_eq_right (by omega), ← Group.Generators.wordLength_inv, ← hh,
      pulse_pow_length p n _ (Or.inr (by omega))]

theorem stableWordLength_pulse :
    (C).stableWordLength (pulse p n) = if p n = 0 then ((4 * n + 4 : ℕ) : ℝ) else 0 := by
  split
  · rename_i h
    apply le_antisymm
    · exact ((C).stableWordLength_le_length _).trans (Nat.cast_le.mpr (pulse_length p n))
    · apply (C).le_stableWordLength
      intro m
      rw [pulse_pow_length p n m (Or.inl h), Nat.cast_mul, mul_comm]
  · rename_i h
    apply le_antisymm _ ((C).stableWordLength_nonneg _)
    have hle := (C).stableWordLength_le_div (pulse p n) h
    have hp : pulse p n ^ p n = 1 := by rw [← orderOf_pulse p n, pow_orderOf_eq_one]
    simpa [hp] using hle

theorem pulse_full_speed_iff :
    (C).stableWordLength (pulse p n) = (4 * n + 4 : ℕ) ↔ p n = 0 := by
  rw [stableWordLength_pulse]
  split
  · simp [*]
  · rename_i h
    exact iff_of_false (Nat.cast_pos.mpr (by omega : 0 < 4 * n + 4)).ne h

theorem pulse_straight_iff {w : Word} (hw : (C).wordProd w = pulse p n)
    (hl : w.length = 4 * n + 4) :
    (∀ m, (C).IsGeodesic (List.replicate m w).flatten) ↔ p n = 0 := by
  rw [← Group.Generators.stableWordLength_eq_length_iff, hw, hl, pulse_full_speed_iff]

/-- The signed spelling used to isolate the n-th coordinate. -/
def pulseWord (n : ℕ) : Word :=
  let t : Word := (List.replicate n [(0, true)]).flatten
  (List.replicate 2 ([(2, true)] ++ (t ++ [(1, true)] ++ FreeGroup.invRev t))).flatten

theorem pulseWord_length : (pulseWord n).length = 4 * n + 4 := by
  unfold pulseWord
  simp only [List.length_repeatedWord, List.length_append, List.length_singleton,
    FreeGroup.invRev_length]
  omega

theorem wordProd_pulseWord : (C).wordProd (pulseWord n) = pulse p n := by
  unfold pulseWord pulse
  simp only [Group.Generators.wordProd_repeatedWord, Group.Generators.wordProd_append,
    Group.Generators.wordProd_invRev]
  simp

theorem pulseWord_straight_iff :
    (∀ m, (C).IsGeodesic (List.replicate m (pulseWord n)).flatten) ↔ p n = 0 :=
  pulse_straight_iff p n (wordProd_pulseWord p n) (pulseWord_length n)

end DelayedCursor
