/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Computability.PowerCutoff
public import GGT.Examples.ComputableCursor
public import GGT.Examples.NoWindowBound
public import GGT.Growth.ComputableWreath

/-!
# Shortest powers are undecidable with a computable word problem

**Sources.** [Arzhantseva, Lafont and Minasyan, Proposition 3.2](https://people.math.osu.edu/lafont.1/jgt-2013-0050.pdf#page=8)
separate word and torsion problems. [Elder and Rechnitzer, §2](https://arxiv.org/pdf/0907.3258#page=2)
discuss finite geodesic decisions. Here the issue is whether a word stays
shortest in every power. Even a test that accepts every such word must
accept arbitrarily long geodesics of stable length one.
-/

@[expose] public section

namespace DelayedCursor

theorem computable_wordTest : Computable wordTest :=
  RestrictedWreath.computable_wordTest computable_test

private theorem power_of_local {w : LampWord} {k : ℕ}
    (h : lamps.HasLocalPowers (k * w.length) w) :
    lamps.IsGeodesic (List.replicate k w).flatten := by
  have hh := h k 0 (k * w.length) (Nat.zero_le _) le_rfl (by omega)
  simpa only [Group.Generators.IsGeodesic, List.drop_zero, Nat.sub_zero,
    ← w.length_repeatedWord k, List.take_length] using hh

/-- A computable test accepting every word with shortest powers cannot exclude
all sufficiently long geodesics of speed one. -/
theorem accepts_slow (T : LampWord → Bool) (hc : Computable T)
    (ht : ∀ w, (∀ m, lamps.IsGeodesic (List.replicate m w).flatten) → T w = true)
    (r : ℕ) :
    ∃ w : LampWord, r < w.length ∧ lamps.IsGeodesic w ∧
      lamps.stableWordLength (lamps.wordProd w) = 1 ∧ T w = true := by
  let A := (Finset.univ : Finset ((Unit ⊕ Fin 3) × Bool)).toList
  obtain ⟨F, hF, hf⟩ := lamps.exists_computable_cutoff A (by simp [A]) wordTest
    wordTest_iff T ht computable_wordTest hc
  obtain ⟨w, p, hr, hp, hb, hs, hk⟩ := exact_delay F hF r
  have hw := power_of_local ((hk _).mpr (Nat.mul_le_mul_right w.length hp.one_lt.le))
  refine ⟨w, hr, by simpa using hw, hs, hf _ w le_rfl ?_⟩
  exact power_of_local ((hk _).mpr (Nat.mul_le_mul_right _ hb.le))

/-- Even a promise that the input itself is shortest does not suffice. -/
theorem no_decider_on_geodesics :
    ¬∃ T : LampWord → Bool, Computable T ∧ ∀ w, lamps.IsGeodesic w →
      (T w = true ↔ ∀ m, lamps.IsGeodesic (List.replicate m w).flatten) := by
  rintro ⟨T, hc, ht⟩
  have hacc (w : LampWord) (hw : ∀ m, lamps.IsGeodesic (List.replicate m w).flatten) :
      T w = true := (ht w (by simpa using hw 1)).mpr hw
  obtain ⟨w, hw, hg, hs, he⟩ := accepts_slow T hc hacc 1
  have hh := (lamps.stableWordLength_eq_length_iff w).mpr ((ht w hg).mp he)
  rw [hs] at hh
  exact (show (1 : ℝ) < w.length by exact_mod_cast hw).ne hh

/-- The language of words whose every repetition is shortest is undecidable. -/
theorem no_decider :
    ¬∃ T : LampWord → Bool, Computable T ∧
      ∀ w, T w = true ↔ ∀ m, lamps.IsGeodesic (List.replicate m w).flatten := by
  rintro ⟨T, hc, ht⟩
  exact no_decider_on_geodesics ⟨T, hc, fun w _ ↦ ht w⟩

/-- No computable classifier can even recognise speed greater than one
on shortest words. -/
theorem no_speed_threshold :
    ¬∃ T : LampWord → Bool, Computable T ∧ ∀ w, lamps.IsGeodesic w →
      (T w = true ↔ 1 < lamps.stableWordLength (lamps.wordProd w)) := by
  rintro ⟨T, hc, ht⟩
  let U := fun w : LampWord ↦ decide (w.length ≤ 1) || T w
  have hu : Computable U := Primrec.or.to_comp.comp
    (Primrec.nat_le.decide.to_comp.comp Computable.list_length (Computable.const 1)) hc
  have hacc (w : LampWord) (hw : ∀ m, lamps.IsGeodesic (List.replicate m w).flatten) :
      U w = true := by
    unfold U
    rw [Bool.or_eq_true, decide_eq_true_iff,
      ht w (by simpa using hw 1), (lamps.stableWordLength_eq_length_iff w).mpr hw]
    exact (le_or_gt w.length 1).imp_right fun h ↦ by exact_mod_cast h
  obtain ⟨w, hw, hg, hs, he⟩ := accepts_slow U hu hacc 1
  simp [U, hw.not_ge, ht w hg, hs] at he

/-- Even on shortest inputs, a computable natural-valued estimate cannot
approximate stable word length within fixed multiplicative and additive errors. -/
theorem no_coarse_estimate (c b : ℕ) :
    ¬∃ f : LampWord → ℕ, Computable f ∧ ∀ w, lamps.IsGeodesic w →
      (f w : ℝ) ≤ c * lamps.stableWordLength (lamps.wordProd w) + b ∧
      lamps.stableWordLength (lamps.wordProd w) ≤ (c : ℝ) * f w + b := by
  rintro ⟨f, hf, h⟩
  let T := fun w : LampWord ↦ decide (w.length ≤ c * f w + b)
  have ht : Computable T := Primrec.nat_le.decide.to_comp.comp Computable.list_length
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const c) hf)
      (Computable.const b))
  have hacc (w : LampWord) (hw : ∀ m, lamps.IsGeodesic (List.replicate m w).flatten) :
      T w = true := by
    have he := (h w (by simpa using hw 1)).2
    rw [(lamps.stableWordLength_eq_length_iff w).mpr hw] at he
    exact decide_eq_true (by exact_mod_cast he : w.length ≤ c * f w + b)
  obtain ⟨w, hw, hg, hs, he⟩ := accepts_slow T ht hacc (c * (c + b) + b)
  have hu := (h w hg).1
  rw [hs, mul_one] at hu
  have hle : f w ≤ c + b := by exact_mod_cast hu
  exact hw.not_ge ((of_decide_eq_true he).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left c hle) _))

end DelayedCursor
