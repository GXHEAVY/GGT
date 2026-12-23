/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Metric.Shortcut
public import GGT.Metric.WordHyperbolic

/-!
# Shortening null words

**Source.** Löh, *Geometric Group Theory*,
[Lemma 6.4.8 and Theorem 6.4.7](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf#page=178).
Take the sequence of partial products. We can work with an arbitrary
nonempty null word, including one with adjacent inverse letters.
-/

@[expose] public section

namespace Group.Generators

open Metric

variable {G ι : Type*} [Group G] (P : Generators G ι)

/-- Every nonempty null word has a contiguous block of at most L letters
which can be replaced by a shorter block representing the same element. -/
def HasShortcuts (L : ℕ) : Prop :=
  ∀ w : List (ι × Bool), w ≠ [] → P.wordProd w = 1 →
    ∃ a u b v : List (ι × Bool), w = a ++ u ++ b ∧ u.length ≤ L ∧
      v.length < u.length ∧ P.wordProd u = P.wordProd v

theorem dist_prefix (w : List (ι × Bool)) {i j : ℕ} (hij : i ≤ j) :
    let := P.normedGroup
    dist (P.wordProd (w.take i)) (P.wordProd (w.take j)) =
      (P.wordLength (P.wordProd ((w.drop i).take (j - i))) : ℝ) := by
  change (P.wordLength ((P.wordProd (w.take i))⁻¹ * P.wordProd (w.take j)) : ℝ) = _
  have he : w.take j = w.take i ++ (w.drop i).take (j - i) := by
    rw [← List.take_add, Nat.add_sub_of_le hij]
  rw [he, wordProd_append, inv_mul_cancel_left]

/-- A bound with twice the product error strictly less than r gives
shortcuts on blocks of length at most 2r. -/
theorem hasShortcuts_of_bound {δ : ℝ} {r : ℕ}
    (h : let := P.normedGroup; HasGromovProductBound G δ) (hr : 2 * δ < r) :
    P.HasShortcuts (2 * r) := by
  let := P.normedGroup
  intro w hw he
  let f (i : ℕ) := P.wordProd (w.take i)
  have hd (i j : ℕ) (hij : i ≤ j) (_ : j ≤ w.length) :
      dist (f i) (f j) ≤ (↑(j - i) : ℝ) := by
    unfold f
    rw [P.dist_prefix w hij]
    exact Nat.cast_le.mpr ((P.wordLength_wordProd_le _).trans (List.length_take_le _ _))
  have hc : f w.length = f 0 := by simp [f, he]
  obtain ⟨i, j, hij, hj, hl, hs⟩ :=
    h.exists_shortcut hr f (List.length_pos_iff.mpr hw) hc hd
  let u := (w.drop i).take (j - i)
  have hu : u.length = j - i := by simp [u]; omega
  change dist (P.wordProd (w.take i)) (P.wordProd (w.take j)) < _ at hs
  rw [P.dist_prefix w hij.le] at hs
  obtain ⟨v, hv, hvu⟩ := P.exists_isGeodesic (P.wordProd u)
  refine ⟨w.take i, u, w.drop j, v, ?_, hu.le.trans hl, ?_, hvu.symm⟩
  · unfold u
    rw [← List.take_add, Nat.add_sub_of_le hij.le, List.take_append_drop]
  · rw [← hv.eq, hvu, hu]
    exact Nat.cast_lt.mp hs

theorem exists_shortcuts (h : P.HasHyperbolicMetric) : ∃ L, P.HasShortcuts L := by
  obtain ⟨δ, hd⟩ := h
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * δ)
  exact ⟨_, P.hasShortcuts_of_bound hd (r := r) hr⟩

end Group.Generators
