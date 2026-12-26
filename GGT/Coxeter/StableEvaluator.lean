/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

public import GGT.Coxeter.StableColors
public import Mathlib.Data.Finset.SymmDiff

/-!
# Evaluating stable length on expressions

**Sources.** [Dyer (4.1.1)–(4.1.2)](https://arxiv.org/pdf/1108.5557#page=15)
gives the inversion cocycle. Compare
[Januszkiewicz, Lemmas 1–3](https://www.impan.pl/shop/publication/transaction/download/product/88898#page=3)
on the product of trees. Our evaluator uses finite sets and counts colors
only where they occur. Its correctness requires an explicit model of the
group, a suitable homomorphism and a positive exponent fixing the colors.
-/

@[expose] public section

namespace CoxeterSystem

open scoped symmDiff

variable {B W H : Type*} [Group W] {M : CoxeterMatrix B}

/-- Read a word from the right. A leading letter transports the previous
inversions and toggles its own wall. -/
def wallLabels [DecidableEq W] (s : B → W) : List B → Finset W
  | [] => ∅
  | i :: l => {s i} ∆ (wallLabels s l).image (MulAut.conj (s i))

/-- Sum the positive increments of the color counts. A color absent
from the second set contributes zero. -/
def colorIncrement [DecidableEq H] (color : W → H) (S T : Finset W) : ℕ :=
  ∑ c ∈ T.image color,
    ((T.filter fun t ↦ color t = c).card - (S.filter fun t ↦ color t = c).card)

/-- Evaluate on d and 2d copies of the input word. Use an exponent d > 0
such that the image of the d-th power commutes with every color. -/
def speedFromWalls [DecidableEq W] [DecidableEq H] (s : B → W) (color : W → H)
    (d : ℕ) (l : List B) : ℕ :=
  colorIncrement color (wallLabels s (List.replicate d l).flatten)
    (wallLabels s (List.replicate (2 * d) l).flatten) / d

variable (cs : CoxeterSystem M W)

@[simp]
theorem leftInversions_simple (i : B) : cs.leftInversions (cs.simple i) = {cs.simple i} := by
  have h : cs.IsReduced [i] := by simp [IsReduced, wordProd_cons, length_simple]
  simpa [wordProd_cons] using cs.leftInversions_wordProd h

theorem coe_wallLabels [DecidableEq W] (l : List B) :
    (↑(wallLabels cs.simple l) : Set W) = cs.leftInversions (cs.wordProd l) := by
  induction l with
  | nil => simp [wallLabels]
  | cons i l ih =>
    rw [wallLabels, wordProd_cons, cs.leftInversions_mul, cs.leftInversions_simple,
      Finset.coe_symmDiff, Finset.coe_singleton, Finset.coe_image, ih]

variable [Group H] [DecidableEq W] [DecidableEq H]

private theorem colorIncrement_eq (f : W →* H) (l k : List B) {C : Finset H}
    (hc : ∀ t ∈ cs.leftInversions (cs.wordProd k), f t ∈ C) :
    colorIncrement f (wallLabels cs.simple l) (wallLabels cs.simple k) =
      ∑ c ∈ C, (cs.colorLength f c (cs.wordProd k) - cs.colorLength f c (cs.wordProd l)) := by
  have he (w : List B) (c : H) :
      ((wallLabels cs.simple w).filter fun t ↦ f t = c).card =
        cs.colorLength f c (cs.wordProd w) := by
    rw [← Set.ncard_coe_finset, colorLength, inversionsOfColor, ← cs.coe_wallLabels]
    congr 1
    ext
    simp
  unfold colorIncrement
  simp only [he]
  have sub : (wallLabels cs.simple k).image f ⊆ C := by
    intro c hc'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hc'
    exact hc t (by rw [← cs.coe_wallLabels]; exact ht)
  refine Finset.sum_subset sub ?_
  intro c _ hc
  rw [← he, Finset.card_eq_zero.mpr, Nat.zero_sub]
  exact Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦ hc
    (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mp ht⟩)

variable {cs} {f : W →* H}

/-- A certificate for a chosen exponent suffices. The target need not
be finite and no enumeration of the group is used. -/
theorem PreservesFiniteExponents.speedFromWalls_eq
    (hf : cs.PreservesFiniteExponents f) {d : ℕ} (hd : 0 < d) (l : List B)
    (h : ∀ t, Commute (f (cs.wordProd l) ^ d) (f t)) :
    (speedFromWalls cs.simple f d l : ℝ) = cs.generators.stableWordLength (cs.wordProd l) := by
  let C := (wallLabels cs.simple (List.replicate d l).flatten).image f
  have hm : ∀ t ∈ cs.leftInversions (cs.wordProd l ^ d), f t ∈ C := by
    rw [← cs.wordProd_repeatedWord, ← cs.coe_wallLabels]
    exact fun t ht ↦ Finset.mem_image_of_mem f ht
  have hc (t : W) : Commute (f (cs.wordProd l ^ d)) (f t) := by rw [map_pow]; exact h t
  have hm' : ∀ t ∈ cs.leftInversions (cs.wordProd (List.replicate (2 * d) l).flatten), f t ∈ C := by
    rw [cs.wordProd_repeatedWord, Nat.mul_comm, pow_mul]
    exact mem_colors_pow hc hm 2
  have hs := hf.stableWordLength_of_colors hc hm
  obtain ⟨k, hk⟩ := cs.stableWordLength_integral (cs.wordProd l)
  rw [cs.generators.stableWordLength_pow, hk] at hs
  have hn : d * k = ∑ c ∈ C, (cs.colorLength f c ((cs.wordProd l ^ d) ^ 2) -
      cs.colorLength f c (cs.wordProd l ^ d)) := by exact_mod_cast hs
  rw [speedFromWalls, colorIncrement_eq _ _ _ _ hm', cs.wordProd_repeatedWord,
    cs.wordProd_repeatedWord,
    Nat.mul_comm 2 d, pow_mul, ← hn,
    Nat.mul_div_cancel_left _ hd, hk]


end CoxeterSystem
