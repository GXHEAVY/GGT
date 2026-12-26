/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Growth.StableWordLength
public import GGT.Presentation.Rotations
import Mathlib.Tactic.Linarith

/-!
# Stable speed of a periodic word

**Sources.** Antolín and Ciobanu,
[Notation 4.7, p. 8](https://pure.hw.ac.uk/ws/portalfiles/portal/24091400/AHRivin_26.pdf#page=9)
use a local test on repetitions. [Touikan, Theorem 3.8.4](https://ntouikan.ext.unb.ca/MATH6022/IntroCGGT/html_output/section-20.html)
motivates the local-to-global bound. Here the finite test gives a lower bound on
stable length, while testing all windows characterises exact equality.
-/

@[expose] public section

namespace Group.Generators

open Metric

variable {G ι : Type*} [Group G] (P : Generators G ι) (w : List (ι × Bool))

theorem IsGeodesic.drop {P : Generators G ι} {u : List (ι × Bool)} (hu : P.IsGeodesic u)
    (n : ℕ) : P.IsGeodesic (u.drop n) := by
  have h := P.wordLength_mul_le (P.wordProd (u.take n)) (P.wordProd (u.drop n))
  rw [← wordProd_append, List.take_append_drop, hu.eq] at h
  have h' := P.wordLength_wordProd_le (u.take n)
  rw [List.length_take] at h'
  apply Nat.le_antisymm (P.wordLength_wordProd_le _)
  rw [List.length_drop]
  omega

theorem wordProd_repeatedWord (m : ℕ) :
    P.wordProd (List.replicate m w).flatten = P.wordProd w ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, wordProd_append, ih, pow_succ']

/-- Full stable speed is equivalent to every power being written without wasted letters. -/
theorem stableWordLength_eq_length_iff :
    P.stableWordLength (P.wordProd w) = w.length ↔
      ∀ m : ℕ, P.IsGeodesic (List.replicate m w).flatten := by
  constructor
  · intro he m
    have h := P.stableWordLength_le_length (P.wordProd w ^ m)
    rw [stableWordLength_pow, he] at h
    apply Nat.le_antisymm (P.wordLength_wordProd_le _)
    rw [wordProd_repeatedWord, List.length_repeatedWord]
    exact_mod_cast h
  · intro h
    apply le_antisymm ((P.stableWordLength_le_length _).trans
      (Nat.cast_le.mpr (P.wordLength_wordProd_le _)))
    apply P.le_stableWordLength
    intro n
    rw [← wordProd_repeatedWord, (h n).eq, List.length_repeatedWord, Nat.cast_mul, mul_comm]

theorem stableWordLength_eq_length_iff_all_windows :
    P.stableWordLength (P.wordProd w) = w.length ↔ ∀ k, P.HasLocalPowers k w := by
  rw [stableWordLength_eq_length_iff]
  constructor
  · intro h k
    rw [hasLocalPowers_iff_windows]
    intro i hi
    rw [List.periodicWindow, (((h _).drop i).take k).eq]
    exact w.length_periodicWindow k hi
  · intro h m
    have hu := h (m * w.length) m 0 (m * w.length) (Nat.zero_le _) le_rfl (by omega)
    simpa only [IsGeodesic, List.drop_zero, Nat.sub_zero, ← w.length_repeatedWord m,
      List.take_length]
      using hu

/-- For the vertex hyperbolicity convention, one radius already suffices for half speed. -/
theorem half_length_le_stableWordLength {δ : ℝ} {r : ℕ}
    (h : let := P.normedGroup; HasGromovProductBound G δ) (hr : 4 * δ < r)
    (hw : P.HasLocalPowers (2 * r) w) :
    (w.length : ℝ) / 2 ≤ P.stableWordLength (P.wordProd w) := by
  apply P.le_stableWordLength
  intro n
  have hl : (n : ℝ) * w.length ≤ 2 * P.wordLength (P.wordProd w ^ n) := by
    exact_mod_cast (P.length_pow_of_local h hr hw n).1
  linarith

end Group.Generators
